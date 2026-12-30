module
public import EndSigned

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}
namespace SiteData
open ExpansionData
variable (M : Reduction.Model G) (a : Scale p) (v : Index M.K)

variable (l : Expansion G p)
def sc (j : Jump) := Cuts.choose (med M a v) ((rules a v).chart.R j) ((rules a v).chart.W j)

lemma path {e f : P × Q} {x t y : P ⊕ Q} (hn : M.layout.diff e ≠ M.layout.diff f)
    (d : Dist v M.layout.Z M.layout.U x t y
      ((sam M).jump v ⟨(e,f),hn⟩)) :
    ∀ᵐ s ∂volume, E M a v (testScore x t y) s =
      sc M a v ((sam M).jump v ⟨(e,f),hn⟩) s := by
  filter_upwards [d.average a] with s h
  unfold E law sc Cuts.choose
  split <;> [exact h.1.symm;exact h.2.symm]

lemma integrateStar {e f : P × Q} {t : P ⊕ Q} (hn : M.layout.diff e ≠ M.layout.diff f)
    {A : ℝ → ℝ} (ha : Integrable A)
    (h : ∀ᵐ s ∂volume, 2*W M a v l t s ≤ A s +
      (2*Jt M a v l e s + cost M a v e s) + (2*Jt M a v l f s + cost M a v f s) +
      2*sc M a v ((sam M).jump v ⟨(e,f),hn⟩) s) :
    2*H M a v l t ≤ (∫ s,A s) + 2*C M a v l e + 2*C M a v l f +
      2*((sam M).jump v ⟨(e,f),hn⟩).base + 4*arch p.H v := by
  let j := (sam M).jump v ⟨(e,f),hn⟩
  have z : Integrable (sc M a v j) ∧
      (∫ s, sc M a v j s) = j.score (rules a v).k (med M a v) :=
    (rules a v).chart.single j _
  have u (i) : Integrable (cost M a v i) := (rules a v).int _
  have w (i) := ((jInt M a v l i).const_mul 2).add (u i)
  have g := integral_mono_ae ((wInt M a v l t).const_mul 2)
    (((ha.add (w e)).add (w f)).add (z.1.const_mul 2)) h
  erw [integral_add ((ha.add (w e)).add (w f)) (z.1.const_mul _),
    integral_add (ha.add (w e)) (w f),integral_add ha (w e),
    integral_add ((jInt M a v l e).const_mul _) (u e),
    integral_add ((jInt M a v l f).const_mul _) (u f)] at g
  simp only [integral_const_mul,z.2] at g
  have b (i) : (∫ s,cost M a v i s) ≤ arch p.H v := (rules a v).full _
  have c : j.c + 4*(rules a v).k.cost ≤ arch p.H v := (rules a v).bound
  have g0 : 0 ≤ j.gain (med M a v) := le_max_left _ _
  unfold H C
  change _ ≤ _ + 2*j.base + _
  linarith only [g,b e,b f,c,g0,j.uniform (rules a v).k (med M a v)]

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
