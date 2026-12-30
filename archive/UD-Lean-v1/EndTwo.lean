module
public import EndStar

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

lemma firstStar {e f : P × Q} {x t y : P ⊕ Q} (hn : M.layout.diff e ≠ M.layout.diff f)
    (d : Dist v M.layout.Z M.layout.U x t y ((sam M).jump v ⟨(e,f),hn⟩))
    (u : ∀ i, co (key l i) (i x) (i t) = joint l e i)
    (w : ∀ i, co (key l i) (i y) (i t) = joint l f i) :
    2*H M a v l t ≤ H M a v l x+H M a v l y + 2*C M a v l e + 2*C M a v l f +
      2*((sam M).jump v ⟨(e,f),hn⟩).base + 4*arch p.H v := by
  unfold H
  rw [←integral_add (wInt M a v l x) (wInt M a v l y)]
  apply integrateStar M a v l hn (A:=fun s => W M a v l x s + W M a v l y s)
    ((wInt M a v l x).add (wInt M a v l y))
  filter_upwards [path M a v hn d] with s hs
  have b (i : Labels P Q) : 2*miss l t i ≤ miss l x i+miss l y i +
      2*joint l e i + 2*joint l f i + 2*testScore x t y i := by
    rw [←u,←w]
    exact local1 _ _ _ _
  have k := (law M a v s).mono b
  simp only [Mass.mul,Mass.add] at k
  rw [←hs]
  exact add_le_add_left (add_le_add
    (add_le_add_right (le_add_of_nonneg_right ((rules a v).nonneg _ _)) _)
    (le_add_of_nonneg_right ((rules a v).nonneg _ _))) _ |>.trans' k

lemma secondStar {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q)
    (hn : M.layout.diff (x,q) ≠ M.layout.diff (y,q))
    (d : Dist v M.layout.Z M.layout.U (.inl x) (.inr q) (.inl y)
      ((sam M).jump v ⟨((x,q),(y,q)),hn⟩)) :
    2*H M a v l (.inr q) ≤ |ord M v (x,q)-ord M v (y,q)| +
      2*C M a v l (x,q) + 2*C M a v l (y,q) +
      2*((sam M).jump v ⟨((x,q),(y,q)),hn⟩).base + 4*arch p.H v := by
  let e := (x,q)
  let f := (y,q)
  have b : (∫ s, |delta (ord M v e) (ord M v f) s|) = |ord M v e-ord M v f| := by
    simpa only [Real.norm_eq_abs] using absStep (ord M v e) (ord M v f)
  rw [←b]
  apply integrateStar M a v l hn (A:=fun s => |delta (ord M v e) (ord M v f) s|)
    (stepIntegral _ _).1.abs
  filter_upwards [path M a v hn d,proofErr M a v hx,proofErr M a v hy] with s hs sx sy
  have k (i : Labels P Q) : 2*miss l (.inr q) i ≤ |dev M a v e s-dev M a v f s| +
      (2*joint l e i + |gapB e i-dev M a v e s|) +
      (2*joint l f i + |gapB f i-dev M a v f s|) +
      2*testScore (.inl x) (.inr q) (.inl y) i := local2 _ _ _ _ _ _
  have g := (law M a v s).mono k
  simp only [Mass.mul,Mass.add,Mass.const,unit,mul_one] at g
  have r : |dev M a v e s-dev M a v f s| ≤ |delta (ord M v e) (ord M v f) s| := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    simp only [delta,sub_sub_sub_cancel_right,le_refl]
  rw [←hs]
  exact g.trans (add_le_add_left (add_le_add (add_le_add r (add_le_add_right sx _))
    (add_le_add_right sy _)) _)

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
