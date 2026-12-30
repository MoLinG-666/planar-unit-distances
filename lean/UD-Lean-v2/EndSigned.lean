module
public import EndOverlap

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
lemma perEdge {x : P} {q : Q} (he : G.edge x q) :
    ∀ᵐ s ∂volume, |dev M a v (x,q) s - (W M a v l (.inl x) s + W M a v l (.inr q) s)| ≤
      2*Jt M a v l (x,q) s + cost M a v (x,q) s := by
  filter_upwards [proofErr M a v he] with s hs
  let e := (x,q)
  let d := dev M a v e s
  let m := law M a v s
  have h (i : Labels P Q) : |d-(miss l (.inl x) i+miss l (.inr q) i)| ≤
      2*joint l e i+|gapB e i-d| := by
    have k : gapB e i ≤ miss l (.inl x) i + miss l (.inr q) i ∧
        miss l (.inl x) i + miss l (.inr q) i ≤ gapB e i + 2*joint l e i :=
      basic (key l i) _ _
    have z : 0 ≤ joint l e i := bit_nn _
    rw [abs_le];constructor <;>
      linarith only [k.1,k.2,z,le_abs_self (gapB e i-d),neg_le_abs (gapB e i-d)]
  have k := m.mono (fun i => (abs_le.mp (h i)).2)
  have g := m.mono (fun i => show miss l (.inl x) i+miss l (.inr q) i-d ≤ 2*joint l e i+|gapB e i-d| by linarith only [(abs_le.mp (h i)).1])
  simp only [Mass.sub,Mass.add,Mass.mul,Mass.const,show m.total = 1 from unit M a v s,mul_one] at k g
  have z : m.E (fun i => |gapB e i-d|) ≤ cost M a v (x,q) s := hs
  change |d-(m.E (miss l (.inl x))+m.E (miss l (.inr q)))| ≤ 2*m.E (joint l (x,q))+_
  rw [abs_le]
  constructor
  · rw [←neg_sub (m.E _ + m.E _) d,neg_le_neg_iff]; exact g.trans (add_le_add_right z _)
  · exact k.trans (add_le_add_right z _)

lemma integrateGap {f g j c : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hj : Integrable j) (hc : Integrable c) (h : ∀ᵐ s ∂volume, |f s-g s| ≤ 2*j s + c s) :
    |(∫ s, f s)-(∫ s, g s)| ≤ 2*(∫ s, j s)+(∫ s, c s) := by
  rw [←integral_sub hf hg,←integral_const_mul,←integral_add (hj.const_mul _) hc]
  exact (abs_integral_le_integral_abs).trans (integral_mono_ae (hf.sub hg).abs ((hj.const_mul _).add hc) h)

lemma deviation {x : P} {q : Q} (he : G.edge x q) :
    |(|ord M v (x,q)-med M a v|)-(H M a v l (.inl x)+H M a v l (.inr q))| ≤
      2*C M a v l (x,q) + arch p.H v := by
  have h := integrateGap (f := dev M a v (x,q)) (g := fun s =>
    W M a v l (.inl x) s+W M a v l (.inr q) s) (c := cost M a v (x,q))
    (stepIntegral _ _).1.abs ((wInt M a v l _).add (wInt M a v l _))
    (jInt M a v l _) ((rules a v).int _) (perEdge M a v l he)
  rw [integral_add (wInt M a v l _) (wInt M a v l _)] at h
  have j : (∫ s,dev M a v (x,q) s) = |ord M v (x,q)-med M a v| := by
    simpa only [Real.norm_eq_abs,dev] using absStep (ord M v (x,q)) (med M a v)
  rw [j] at h
  exact h.trans (add_le_add_right ((rules a v).full _) _)

lemma signed {x : P} {q : Q} (he : G.edge x q) :
    |ord M v (x,q)-med M a v-(U M a v l (.inl x)+U M a v l (.inr q))| ≤
      2*C M a v l (x,q) + arch p.H v := by
  have k := stepIntegral (ord M v (x,q)) (med M a v)
  let f := fun i s => sign M a v s * W M a v l i s
  have b : ∀ᵐ s ∂volume, |delta (ord M v (x,q)) (med M a v) s -
      (f (.inl x) s+f (.inr q) s)| ≤ 2*Jt M a v l (x,q) s + cost M a v (x,q) s := by
    filter_upwards [perEdge M a v l he] with s hs
    unfold f
    rw [←mul_add]
    have e : delta (ord M v (x,q)) (med M a v) s = sign M a v s * dev M a v (x,q) s := by
      unfold sign dev delta
      split
      next t => rw [bit_of t,abs_of_nonpos (sub_nonpos.mpr (bit_le _))];ring
      next t => rw [bit_not t,sub_zero,abs_of_nonneg (bit_nn _),one_mul]
    rw [e,←mul_sub,abs_mul,show |sign M a v s| = 1 by unfold sign;split <;> simp,one_mul]
    exact hs
  have g := integrateGap k.1 (g := fun s => f (.inl x) s + f (.inr q) s)
    ((uInt M a v l _).add (uInt M a v l _)) (jInt M a v l _)
    (c := cost M a v (x,q)) ((rules a v).int _) b
  rw [k.2,integral_add (uInt M a v l _) (uInt M a v l _)] at g
  exact g.trans (add_le_add_right ((rules a v).full _) _)

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
