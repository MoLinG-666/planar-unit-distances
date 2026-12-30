module
public import QuantNumDisk
public import SquareGeometry
public import RichCircles.GridGeometry

/-! Transferring probability mass through a rotated, translated square grid. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open Cuts Cuts.GridPatterns Finset
open scoped Classical
variable {X Y : Type*}

def prob (p : Mass X) (A : X → Prop) := p.E fun i => bit (A i)

lemma bit_mono {A B : Prop} (h : A → B) : bit A ≤ bit B := by
  by_cases ha : A
  · rw [bit_of (h ha)]; exact bit_le _
  rw [bit_not ha]; exact bit_nn _

lemma prob_mono (p : Mass X) {A B : X → Prop} (h : ∀ i, A i → B i) :
    prob p A ≤ prob p B := p.mono fun i => bit_mono (h i)

lemma prob_nn (p : Mass X) (A : X → Prop) : 0 ≤ prob p A := p.nn fun _ => bit_nn _

lemma prob_add_neg (p : Mass X) (hp : p.total = 1) (A : X → Prop) :
    prob p A + prob p (fun i => ¬ A i) = 1 := by
  unfold prob
  rw [←p.add, ←hp]
  apply p.cong
  intro i
  by_cases hi : A i <;> simp [bit, hi]

lemma prob_disjoint (p : Mass X) (hp : p.total = 1) {A B : X → Prop}
    (h : ∀ i, A i → B i → False) : prob p A + prob p B ≤ 1 := by
  unfold prob
  rw [←p.add, ←hp]
  exact p.mono fun i => bitEx (h i)

private def span (x t : ℝ) : Finset ℤ := Icc ⌊x-t⌋ ⌊x+t⌋

private lemma span_mem {x y t : ℝ} (h : |y-x| ≤ t) : ⌊y⌋ ∈ span x t := by
  rw [abs_le] at h
  exact mem_Icc.mpr ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩

private lemma span_size (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((span x t).card : ℝ) ≤ 2+2*t := by
  rw [span, Int.card_Icc]
  have h : ⌊x-t⌋ ≤ ⌊x+t⌋ := Int.floor_mono (by linarith)
  have hh : 0 ≤ ⌊x+t⌋ + 1 - ⌊x-t⌋ := by omega
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hh, Int.cast_sub, Int.cast_add, Int.cast_one]
  linarith only [Int.floor_le (x+t), Int.lt_floor_add_one (x-t)]

private lemma cell_close {f : X → ℂ} {g : Y → ℂ} {m u : ℂ} {l : ℝ}
    (hl : 0 ≤ l) (h : 1 ≤ 2*l*‖m‖) {i : X} {j : Y}
    (hij : square f m u i = square g m u j) :
    dist (g j) (f i) ≤ 2*Real.sqrt 2*l := by
  let a := m * f i + u
  let b := m * g j + u
  have hf : (⌊a.re⌋,⌊a.im⌋) = (⌊b.re⌋,⌊b.im⌋) := hij
  have hs {x : ℝ} (hx : |x| < 1) : x*x ≤ 1 := by
    simpa [sq_abs, ←sq] using pow_le_pow_left₀ (abs_nonneg x) hx.le 2
  have hd : ‖a-b‖ ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Real.sq_sqrt (by norm_num)]
    linarith only [hs (Squares.sameFloor (Prod.mk.inj hf).1),
      hs (Squares.sameFloor (Prod.mk.inj hf).2)]
  rw [show a-b = m*(f i-g j) by unfold a b; ring, norm_mul] at hd
  rw [dist_comm, dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (f i-g j)),
    mul_le_mul_of_nonneg_left hd hl]

private lemma count_cells (p : Mass X) (f : X → ℂ) (m u x : ℂ) {r l : ℝ}
    (hr : 0 ≤ r) (hl : 0 < l) (hm : ‖m‖ * l ≤ 1) :
    (((p.set.filter fun i => dist (f i) x ≤ r).image (square f m u)).card : ℝ)
      ≤ (2+2*r/l)^2 := by
  let a := m*x+u
  let box := span a.re (r/l) ×ˢ span a.im (r/l)
  have sub : (p.set.filter fun i => dist (f i) x ≤ r).image (square f m u) ⊆ box := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hd : ‖(m*f i+u) - a‖ ≤ r/l := by
      rw [show (m*f i+u)-a = m*(f i-x) by unfold a; ring, norm_mul,
        ←dist_eq_norm, le_div_iff₀ hl]
      linarith only [mul_le_mul_of_nonneg_right hm (dist_nonneg (x := f i) (y := x)),
        (mem_filter.mp hi).2]
    have h1 := (Complex.abs_re_le_norm _).trans hd
    have h2 := (Complex.abs_im_le_norm _).trans hd
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    exact mem_product.mpr ⟨span_mem h1, span_mem h2⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card sub))
  rw [show box = _ ×ˢ _ from rfl, card_product, Nat.cast_mul, sq, mul_div_assoc]
  exact mul_le_mul (span_size _ (by positivity)) (span_size _ (by positivity))
    (by positivity) (by positivity)

private lemma histogram (p : Mass X) (f : X → Cell) (s : Finset Cell) :
    prob p (fun i => f i ∈ s) = ∑ j ∈ s, prob p (fun i => f i = j) := by
  unfold prob Mass.E
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum]
  dsimp only
  by_cases h : f i ∈ s
  · rw [sum_eq_single_of_mem (f i) h (fun j _ hj => bit_not (Ne.symm hj)), bit_of h,bit_of rfl]
  · rw [bit_not h, sum_eq_zero (fun j hj => bit_not (fun he : f i = j => h (he.symm ▸ hj)))]

def gap (p : Mass X) (q : Mass Y) (f : X → Cell) (g : Y → Cell) (s : Finset Cell) : ℝ :=
  ∑ j ∈ s, (prob p (fun i => f i = j) - prob q (fun i => g i = j))^2

/-- A mesh between l and 2l with the stated L² discrepancy. -/
def band (p : Mass X) (q : Mass Y) (f : X → ℂ) (g : Y → ℂ) (e l : ℝ) : Prop :=
  ∃ m u : ℂ, 1 ≤ 2*l*‖m‖ ∧ ‖m‖*l ≤ 1 ∧
    ∀ s, gap p q (square f m u) (square g m u) s ≤ e / Real.log 2

lemma band.flip {p : Mass X} {q : Mass Y} {f : X → ℂ} {g : Y → ℂ} {e l : ℝ}
    (H : band p q f g e l) : band q p g f e l := by
  obtain ⟨m,u,h,h',hs⟩ := H
  refine ⟨m,u,h,h',fun s => le_trans (le_of_eq ?_) (hs s)⟩
  exact sum_congr rfl fun _ _ => by ring

/-- Disk transfer with an exact bound on the number of intersected cells. -/
theorem transfer_disk {p : Mass X} {q : Mass Y} {f : X → ℂ} {g : Y → ℂ}
    {r R l e : ℝ} (x : ℂ) (hr : 0 ≤ r) (hl : 0 < l) (hR : r+2*Real.sqrt 2*l < R)
    (H : band p q f g e l) :
    prob p (fun i => dist (f i) x ≤ r) ≤
      prob q (fun j => dist (g j) x < R) + (2+2*r/l)*Real.sqrt (e/Real.log 2) := by
  obtain ⟨m,u,h,h',hs⟩ := H
  let F := square f m u
  let G := square g m u
  let s := (p.set.filter fun i => dist (f i) x ≤ r).image F
  have hlo : prob p (fun i => dist (f i) x ≤ r) ≤ prob p (fun i => F i ∈ s) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bit_mono ?_) (p.pos i)
    exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)
  have hhi : prob q (fun j => G j ∈ s) ≤ prob q (fun j => dist (g j) x < R) := by
    apply prob_mono
    intro j hj
    obtain ⟨i,hi,hij⟩ := mem_image.mp hj
    have hc := cell_close hl.le h (show square f m u i = square g m u j from hij)
    linarith only [hc,hR,(mem_filter.mp hi).2,dist_triangle (g j) (f i) x]
  apply hlo.trans
  apply le_trans _ (add_le_add_left hhi _)
  rw [←sub_le_iff_le_add', histogram, histogram, ←sum_sub_distrib]
  let d := fun j => prob p (fun i => F i = j) - prob q (fun j' => G j' = j)
  have hcs : (∑ j ∈ s, d j)^2 ≤ (s.card:ℝ) * gap p q F G s := by
    simpa [gap, d] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) d
  have he : 0 ≤ gap p q F G s := sum_nonneg fun _ _ => sq_nonneg _
  have hg := hcs.trans (mul_le_mul (count_cells p f m u x hr hl h') (hs s) he (sq_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact le_trans (le_abs_self _) hsqrt

end RichCircles.Quant.Disc
end
