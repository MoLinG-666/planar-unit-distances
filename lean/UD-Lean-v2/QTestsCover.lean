module
public import QTestsSamples
public import QTailBase

/-! For each observed minority partition choose a least-weight vertex
cover of the incident edges on which the labels agree. This choice is
deterministic and independent of the eventual walk partition. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Finset
open MeasureTheory NumberField Paths Real
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P]
    (G : Graph P Q) (i : PartitionBits (P ⊕ Q))

def covers (a : P ⊕ Q → Bool) : Prop :=
  ∀ x q, G.edge x q → i (.inl x) = i (.inr q) → a (.inl x) ∨ a (.inr q)

def price (a : P ⊕ Q → Bool) :=
  Edge.mass G (fun x => a (.inl x)) (fun q => a (.inr q))

lemma least :
    ∃ a, covers G i a ∧ ∀ b, covers G i b → price G a ≤ price G b := by
  have h : (univ.filter (covers G i)).Nonempty :=
    ⟨fun _ => true,mem_filter.mpr ⟨mem_univ _,fun _ _ _ _ => .inl rfl⟩⟩
  obtain ⟨a,ha,hb⟩ := exists_min_image _ (price G) h
  exact ⟨a,(mem_filter.mp ha).2,fun b h => hb b (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def mask := (least G i).choose
def cost := price G (mask G i)
lemma covers_mask : covers G i (mask G i) := (least G i).choose_spec.1

lemma cost_bound : cost G i ≤ 2 := by
  apply le_trans _ (G.inc.const 2).le
  refine G.inc.mono fun e => ?_
  exact (add_le_add (bit_le _) (bit_le _)).trans (by norm_num)

lemma cost_le (j : PartitionBits (P ⊕ Q))
    (h : ∀ x q, G.edge x q → i (.inl x) = i (.inr q) → j (.inl x) ≠ j (.inr q)) :
    cost G i ≤ Tail.ell G j := by
  let a := fun y => decide (j y ≠ QWin.dom G j)
  have ha : covers G i a := by
    intro x q he hz
    simp only [a,decide_eq_true_eq]
    by_contra! hu
    exact h x q he hz (hu.1.trans hu.2.symm)
  exact ((least G i).choose_spec.2 a ha).trans_eq (by
    simp only [price,a,Tail.ell,decide_eq_true_eq])

variable {G} (m : Reduction.Model G)

lemma finite (w : FinitePlace m.K) :
    ∀ᵐ s ∂volume, (sample m (.inr w) false s).E (cost G) ≤
      (sample m (.inr w) true s).E (Tail.ell G) := by
  have he : ∀ᵐ s ∂volume, ∀ e : P × Q, s ≠ -log (w (m.layout.z e.1-m.layout.u e.2)) :=
    ae_all_iff.mpr fun _ => avoid _
  filter_upwards [he] with s hs
  have hx (x : P) (q : Q) (h : G.edge x q) :=
    (tie w m.layout.Z m.layout.U (.inl x) (.inr q) (m.layout.nz x q h)
      (m.layout.reciprocal x q h) s).mpr (hs (x,q))
  by_cases hh : s < mid m (.inr w)
  · simp only [sample,hh,ite_true,Bool.false_eq_true,ite_false,patterns,pure_E]
    exact cost_le _ _ _ fun x q h e f => ((hx x q h).2.mp e) ((hx x q h).1.mp f)
  · simp only [sample,hh,ite_true,Bool.false_eq_true,ite_false,patterns,pure_E]
    exact cost_le _ _ _ fun x q h e f => ((hx x q h).2.mp f) ((hx x q h).1.mp e)

def shift : ℝ := log 64
lemma shift_pos : 0 < shift := log_pos (by norm_num)

omit [Nonempty P] in
lemma separate (w : InfinitePlace m.K) (s t : ℝ) (st : s+t = shift)
    (ω ν : Squares.Frame) (x : P) (q : Q) (h : G.edge x q) :
    let r := encoded (w.embedding ∘ m.layout.Z) s ω
    let c := encoded (w.embedding ∘ m.layout.U) t ν
    r (.inl x) = r (.inr q) → c (.inl x) ≠ c (.inr q) := by
  intro r c hr hc
  have h1 : Squares.hits (w.embedding ∘ m.layout.Z) s (.inl x) (.inr q) ω :=
    (recover _ _ _).mp hr
  have h2 : Squares.hits (w.embedding ∘ m.layout.U) t (.inl x) (.inr q) ν :=
    (recover _ _ _).mp hc
  have z := mul_le_mul (Squares.diameter h1).le (Squares.diameter h2).le
    (by positivity) (by positivity)
  change exp s * ‖w.embedding (m.layout.z x)-w.embedding (m.layout.u q)‖ *
    (exp t * ‖w.embedding (m.layout.w x)-w.embedding (m.layout.b q)‖) ≤ _ at z
  have hn : 0 < w (m.layout.z x - m.layout.u q) := w.val.pos (m.layout.nz _ _ h)
  rw [mul_mul_mul_comm,←exp_add,st,shift,exp_log (by norm_num),←map_sub,←map_sub,
    InfinitePlace.norm_embedding_eq,InfinitePlace.norm_embedding_eq,m.layout.reciprocal x q h,
    show w ((m.layout.z x-m.layout.u q)⁻¹) = (w (m.layout.z x-m.layout.u q))⁻¹ from
      map_inv₀ w.val _,mul_inv_cancel₀ hn.ne',mul_mul_mul_comm 4,mul_self_sqrt (by norm_num)] at z
  norm_num at z

lemma compare {A B : Type} (a : Mass A) (b : Mass B) (ha : a.total = 1) (hb : b.total = 1)
    (f : A → ℝ) (g : B → ℝ) (h : ∀ i j, f i ≤ g j) : a.E f ≤ b.E g := by
  have h' (i : A) : f i ≤ b.E g := by
    have z := b.mono (f:=fun _ => f i) (g:=g) (h i)
    rwa [Mass.const,hb,mul_one] at z
  have z := a.mono (f:=f) (g:=fun _ => b.E g) h'
  rwa [Mass.const,ha,mul_one] at z

lemma compare_push {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → X) (ha : Measurable a) (hb : Measurable b) (f g : X → ℝ)
    (h : ∀ ω ν, f (a ω) ≤ g (b ν)) :
    ((law μ a).push Subtype.val).E f ≤ ((law μ b).push Subtype.val).E g := by
  rw [Mass.push_E,Mass.push_E]
  refine compare _ _ (GridPatterns.total μ a ha) (GridPatterns.total μ b hb) _ _ ?_
  rintro ⟨_,ω,rfl⟩ ⟨_,ν,rfl⟩
  exact h ω ν

lemma pat_le {V K : Type} [Fintype V] [Field K] [NumberField K]
    (w : InfinitePlace K) (z y : V → K) (s t : ℝ)
    (f g : PartitionBits V → ℝ)
    (h : ∀ ω ν, f (encoded (w.embedding ∘ z) s ω) ≤ g (encoded (w.embedding ∘ y) t ν)) :
    (patterns (.inl w) z s).E f ≤ (patterns (.inl w) y t).E g := by
  exact compare_push Squares.frames (encoded (w.embedding ∘ z) s)
    (encoded (w.embedding ∘ y) t) (levelMeas _ _) (levelMeas _ _) f g h

lemma before (w : InfinitePlace m.K) (s : ℝ) (hs : s + shift < mid m (.inl w)) :
    (sample m (.inl w) false s).E (cost G) ≤
      (sample m (.inl w) true (s + shift)).E (Tail.ell G) := by
  have hh : s < mid m (.inl w) := (lt_add_of_pos_right s shift_pos).trans hs
  simp only [sample,hh,hs,ite_true,Bool.false_eq_true,ite_false]
  apply pat_le
  exact fun ω ν => cost_le _ _ _ fun x q h e f =>
    separate m w (s+shift) (-s) (by ring) ν ω x q h f e

lemma after (w : InfinitePlace m.K) (s : ℝ) (hs : mid m (.inl w) ≤ s + -shift) :
    (sample m (.inl w) false s).E (cost G) ≤
      (sample m (.inl w) true (s + -shift)).E (Tail.ell G) := by
  have hh : ¬s < mid m (.inl w) := not_lt.mpr (by linarith only [hs,shift_pos])
  simp only [sample,hh,not_lt.mpr hs,ite_true,Bool.false_eq_true,ite_false]
  apply pat_le
  exact fun ω ν => cost_le _ _ _ (separate m w s (-(s + -shift)) (by ring) ω ν)

end RichCircles.Quant.Tests
end
