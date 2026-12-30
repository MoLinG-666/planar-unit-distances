module
public import EndLevel
public import EndRare

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}

lemma onEdges {f g : P × Q → ℝ} (h : ∀ x q, G.edge x q → f (x,q) ≤ g (x,q)) :
    G.inc.E f ≤ G.inc.E g := by
  rw [←Layout.incE G (fun i => f i.val) _ (fun _ => rfl),←Layout.incE G (fun i => g i.val) _ (fun _ => rfl)]
  exact Mass.mono _ fun i => h _ _ i.property

lemma exchange {T : Type} [Fintype T] (m : Law T) (F : T → ℝ → ℝ) (h : ∀ i, Integrable (F i)) :
    Integrable (fun s => m.E fun i => F i s) ∧
    (∫ s, m.E (fun i => F i s)) = m.E (fun i => ∫ s, F i s) := by
  have a := (toMass m).integrable F h
  have b := (toMass m).integral F h
  simp only [toMass_E] at a b
  exact ⟨a,b⟩

namespace SiteData
open ExpansionData
variable (M : Reduction.Model G) (a : Scale p) (v : Index M.K)

variable (l : Expansion G p)
def W (x : P ⊕ Q) := E M a v (miss l x)
def Jt (x : P × Q) := E M a v (joint l x)
def H (x : P ⊕ Q) := ∫ s, W M a v l x s
def C (x : P × Q) := ∫ s, Jt M a v l x s
def sign (s : ℝ) : ℝ := if s < med M a v then -1 else 1
def U (x : P ⊕ Q) := ∫ s, sign M a v s * W M a v l x s
def fail (s : ℝ) := G.inc.E fun x => cost M a v x s
lemma failInt : Integrable (fail M a v) ∧ (∫ s, fail M a v s) ≤ arch p.H v := by
  have h := exchange G.inc (cost M a v) (fun _ => (rules a v).int _)
  exact ⟨h.1,h.2.trans_le (G.inc.le fun _ => (rules a v).full _)⟩

lemma W0 (x : P ⊕ Q) (s : ℝ) : 0 ≤ W M a v l x s := Mass.nn _ fun _ => bit_nn _
lemma J0 (x : P × Q) (s : ℝ) : 0 ≤ Jt M a v l x s := Mass.nn _ fun _ => bit_nn _
lemma F0 (s : ℝ) : 0 ≤ M.f v s := le_min (G.inc.nonneg fun _ => bit_nn _) (G.inc.nonneg fun _ => bit_nn _)

lemma wr (s : ℝ) : (law M a v s).E (fun i => G.inc.E (fun x => |gapB x i-dev M a v x s|)) =
    G.inc.E (fun x => err M a v x s) := swapLaw _ _ _
lemma errors : ∀ᵐ s ∂volume, G.inc.E (fun x => err M a v x s) ≤ fail M a v s := by
  have h (i : Layout.Inc G) := proofErr M a v i.property
  filter_upwards [ae_all_iff.mpr h] with s hs
  exact onEdges fun x q h => hs ⟨(x,q),h⟩

lemma wInt (x : P ⊕ Q) : Integrable (W M a v l x) := by
  obtain ⟨k,hk,hh⟩ := individual l x
  have m := (((M.integrals v).1.add (failInt M a v).1).const_mul p.H).div_const k
  apply m.mono' (meas M a v _).aestronglyMeasurable
  filter_upwards [errors M a v] with s hs
  erw [Real.norm_eq_abs,abs_of_nonneg (W0 M a v l x s)]
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm]
  have ph : 0 ≤ p.H := by linarith only [p.hH]
  have h (i) : k*miss l x i ≤ p.H*(M.f v s + G.inc.E (fun y => |gapB y i-dev M a v y s|)) := by
    refine (hh i).trans ((control l i).trans (mul_le_mul_of_nonneg_left ?_ ph))
    rw [← eqF M a,←Law.add]
    apply Law.mono; intro y
    exact sub_le_iff_le_add'.mp (le_abs_self _)
  have u := (law M a v s).mono h
  rw [Mass.mul,Mass.mul,Mass.add,Mass.const,unit,mul_one,wr] at u
  exact u.trans (mul_le_mul_of_nonneg_left (add_le_add_right hs _) ph)

lemma jInt (x : P × Q) : Integrable (Jt M a v l x) := by
  apply (wInt M a v l (.inl x.1)).mono' (meas M a v _).aestronglyMeasurable
  filter_upwards with s
  erw [Real.norm_eq_abs,abs_of_nonneg (J0 M a v l x s)]
  exact Mass.mono _ (fun _ => bitMono And.left)

lemma uInt (x : P ⊕ Q) : Integrable (fun s => sign M a v s * W M a v l x s) := by
  have ms : Measurable (sign M a v) := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const
  apply (wInt M a v l x).mono' (ms.mul (meas M a v _)).aestronglyMeasurable
  filter_upwards with s
  erw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (W0 M a v l x s)]
  unfold sign;split <;> simp

lemma coBound :
    G.inc.E (C M a v l) ≤ 2*p.H*p.η * (∫ s, M.f v s) +
      2*p.H/p.τ * (∫ s, M.f v s ^ 2) + 2*p.H*arch p.H v := by
  have z := exchange G.inc (Jt M a v l) (jInt M a v l)
  have h1 := (M.integrals v).1.const_mul (2*p.H*p.η)
  have h2 := (M.integrals v).2.const_mul (2*p.H/p.τ)
  have h3 := (failInt M a v).1.const_mul (2*p.H)
  have ph : 0 ≤ 2*p.H := by linarith only [p.hH]
  unfold C
  rw [←z.2]
  refine le_trans (integral_mono_ae z.1 ((h1.add h2).add h3) ?_) ?_
  · filter_upwards [errors M a v] with s hs
    have u := (law M a v s).mono fun i => rare l i _ _ (eqF M a v s) (F0 M v s) a.pos
    rw [swapLaw,Mass.add,Mass.const,unit,mul_one,Mass.mul,wr] at u
    exact u.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs ph) _)
  · erw [integral_add (h1.add h2) h3,integral_add h1 h2]
    simp only [integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (failInt M a v).2 ph) _

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
