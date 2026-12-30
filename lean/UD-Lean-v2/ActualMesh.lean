module
public import ActualLocal

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open Real (exp log)
namespace Mesh
def key {V : Type} [Fintype V] (i : V → Bool) := Edge.code i
lemma key_eq {V : Type} [Fintype V] (i j : V → Bool) : key i = key j ↔ i=j := Edge.code_eq _ _
def factor := exp (log 800 + 1) / 4
def span (D : ℝ) := ⌈factor * D + 1⌉
def box (D : ℝ) := Finset.Icc (-span D) (span D)
def count (D : ℝ) := (1:ℝ) + ((box D ×ˢ box D).card : ℝ)
lemma count1 (D : ℝ) : 1 ≤ count D := le_add_of_nonneg_right (Nat.cast_nonneg _)
lemma floorBound {a b D : ℝ} (h : |a-b| ≤ factor*D) : ⌊a⌋ - ⌊b⌋ ∈ box D := by
  have u : factor*D+1 ≤ (span D : ℝ) := Int.le_ceil _
  apply Finset.mem_Icc.mpr
  constructor
  · rw [← Int.cast_le (R := ℝ),Int.cast_neg,Int.cast_sub]
    linarith only [(abs_le.mp h).1,Int.lt_floor_add_one a,Int.floor_le b,u]
  · rw [← Int.cast_le (R := ℝ),Int.cast_sub]
    linarith only [(abs_le.mp h).2,Int.floor_le a,Int.lt_floor_add_one b,u]

variable {V : Type}
def distAt (z : V → ℂ) (t : ℝ) (i j : V) := exp t * ‖z i - z j‖
lemma pos (z : V → ℂ) (t : ℝ) (i j : V) : 0 ≤ distAt z t i j := by unfold distAt; positivity
lemma tri (z : V → ℂ) (t : ℝ) (i j k : V) :
    distAt z t i k ≤ distAt z t i j + distAt z t j k := by
  unfold distAt; rw [← mul_add];exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le
lemma symm (z : V → ℂ) (t : ℝ) (i j : V) : distAt z t i j = distAt z t j i := by
  unfold distAt; rw [norm_sub_rev]

variable [Fintype V]
structure Fine (z : V → ℂ) (t : ℝ) (i : PartitionBits V) : Prop where
  close : ∀ x y, i x=i y → distAt z t x y ≤ 1/100
  cover : ∀ (D : ℝ) (x : V) (s : Finset V), (∀ y ∈ s, distAt z t y x ≤ D) →
    ((s.image (fun y => Mesh.key (i y))).card : ℝ) ≤ count D

theorem fine (z : V → ℂ) {t s : ℝ} (l : t+log 800 ≤ s) (h : s ≤ t+log 800+1)
    (ω : Squares.Frame) : Fine z t (encoded z s ω) := by
  have lo : exp t * 800 ≤ exp s := by
    simpa only [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<800)] using Real.exp_le_exp.mpr l
  have hi : exp s / 4 ≤ factor * exp t := by
    have hh := Real.exp_le_exp.mpr h
    rw [add_assoc,Real.exp_add t,mul_comm] at hh
    unfold factor;linarith only [hh]
  let a := scale s ω.1
  let b := Squares.offset ω.2
  let g := square z a b
  constructor
  · intro x y he
    have eq : Squares.hits z s x y ω := (recover _ _ _).mp he
    have hx := Squares.diameter eq
    unfold distAt
    linarith only [mul_le_mul_of_nonneg_right lo (norm_nonneg (z x-z y)),hx,rootBound]
  intro D x S hs
  let decode := fun c : Cell => Mesh.key (fun y : V => decide (c+g x=g y))
  have sub : Set.SurjOn decode (↑(box D ×ˢ box D)) ↑(S.image (fun y => Mesh.key (encoded z s ω y))) := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    refine ⟨g y-g x,?_,?_⟩
    · have d : ‖(a*z y+b)-(a*z x+b)‖ ≤ factor * D := by
        rw [show a*z y+b-(a*z x+b) = a*(z y-z x) by ring,norm_mul]
        have ha : ‖a‖ ≤ factor * exp t := by rw [Squares.scaledNorm];exact hi
        exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
          (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hs y hy) (by unfold factor;positivity))
      have dr := (Complex.abs_re_le_norm _).trans d
      have di := (Complex.abs_im_le_norm _).trans d
      rw [Complex.sub_re] at dr
      rw [Complex.sub_im] at di
      exact mem_product.mpr ⟨floorBound dr,floorBound di⟩
    · unfold decode; rw [sub_add_cancel];rfl
  exact (Nat.cast_le.mpr (card_le_card_of_surjOn _ sub)).trans (le_add_of_nonneg_left zero_le_one)
end Mesh

end RichCircles.Cuts.Arithmetic
end
