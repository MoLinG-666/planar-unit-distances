module
public import PlaceMedian

/-! One finite-place partition on the whole vertex set. Both tests
are closed. The exact exceptional levels are recorded below. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open NumberField Real MeasureTheory GridPatterns
open scoped Classical
variable {K V E : Type*} [Field K] [NumberField K]
variable (v : FinitePlace K) (z w : V → K)

def cell (s : ℝ) : PartitionBits V :=
  fun x y => decide (v (z x-z y) ≤ exp (-s))

theorem cell_measurable : Measurable (cell v z) := by
  refine Measurable.of_eval (fun x => Measurable.of_eval (fun y => ?_))
  have h : Measurable (fun s : ℝ => if v (z x-z y) ≤ exp (-s) then true else false) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id.neg.exp)
      measurable_const measurable_const
  simpa [cell] using h

theorem joint_measurable :
    Measurable (fun s => (cell v z s,cell v w (-s))) :=
  (cell_measurable v z).prodMk ((cell_measurable v w).comp measurable_id.neg)

theorem cell_iff (s : ℝ) (x y : V) :
    cell v z s x = cell v z s y ↔ v (z x-z y) ≤ exp (-s) := by
  have trans (i j k : V) (a : v (z i-z j) ≤ exp (-s)) (b : v (z j-z k) ≤ exp (-s)) :
      v (z i-z k) ≤ exp (-s) := by
    have h := (v.add_le (z i-z j) (z j-z k)).trans (max_le a b)
    rwa [sub_add_sub_cancel] at h
  constructor
  · intro h
    simpa [cell,(exp_pos (-s)).le] using congrFun h y
  · intro h
    have g : v (z y-z x) ≤ exp (-s) := by
      change v.val _ ≤ _
      rw [← neg_sub,v.val.map_neg]
      exact h
    funext k
    exact decide_eq_decide.mpr ⟨trans _ _ _ g,trans _ _ _ h⟩

lemma row (s : ℝ) (x y : V) (h : z x-z y ≠ 0) :
    cell v z s x = cell v z s y ↔ s ≤ -log (v (z x-z y)) := by
  rw [cell_iff,← log_le_iff_le_exp (show 0 < v (z x-z y) from v.val.pos h)]
  constructor <;> intro ha <;> linarith only [ha]

lemma col (s : ℝ) (x y : V) (h : w x-w y ≠ 0) :
    cell v w (-s) x = cell v w (-s) y ↔ log (v (w x-w y)) ≤ s := by
  rw [cell_iff,neg_neg,log_le_iff_le_exp (show 0 < v (w x-w y) from v.val.pos h)]

def consistent (x y : V) (s : ℝ) :=
  (cell v z s x = cell v z s y ↔ s < -log (v (z x-z y))) ∧
  (cell v w (-s) x = cell v w (-s) y ↔ ¬s < -log (v (z x-z y)))

theorem edge (x y : V) (h : z x-z y ≠ 0) (e : w x-w y = (z x-z y)⁻¹) (s : ℝ) :
    (cell v z s x = cell v z s y ↔ s ≤ -log (v (z x-z y))) ∧
    (cell v w (-s) x = cell v w (-s) y ↔ -log (v (z x-z y)) ≤ s) := by
  refine ⟨row v z s x y h,?_⟩
  rw [col v w s x y (by rw [e]; exact inv_ne_zero h),e]
  change log (v.val _) ≤ s ↔ _
  rw [map_inv₀,log_inv]
  rfl

theorem tie (x y : V) (h : z x-z y ≠ 0) (e : w x-w y = (z x-z y)⁻¹) (s : ℝ) :
    consistent v z w x y s ↔ s ≠ -log (v (z x-z y)) := by
  have t := edge v z w x y h e s
  rw [consistent,t.1,t.2,not_lt]
  exact ⟨fun a hx => (a.1.mp hx.le).ne hx,fun a =>
    ⟨⟨fun b => lt_of_le_of_ne b a,le_of_lt⟩,Iff.rfl⟩⟩

theorem common_levels [Finite E] (x y : E → V)
    (h : ∀ i, z (x i)-z (y i) ≠ 0) (e : ∀ i, w (x i)-w (y i) = (z (x i)-z (y i))⁻¹) :
    ∀ᵐ s ∂volume, ∀ i, consistent v z w (x i) (y i) s := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [avoid (-log (v (z (x i)-z (y i))))] with s hs
  exact (tie v z w _ _ (h i) (e i) s).mpr hs

/-- Arbitrary positive finite local multiplicities can equivalently be
put in the weights, with matching change of scale on the level axis. -/
theorem rescale {d : ℝ} (hd : 0 < d) (x : K) (s : ℝ) :
    (d / degree K * log ((v x) ^ (1/d)) = 1 / degree K * log (v x)) ∧
    ((v x) ^ (1/d) ≤ exp (-s) ↔ v x ≤ exp (-(d*s))) := by
  by_cases h : x = 0
  · have hv : v x = 0 := by rw [h]; exact v.val.map_zero
    simp only [hv,zero_rpow (one_div_pos.mpr hd).ne',log_zero,mul_zero]
    exact ⟨trivial,iff_of_true (exp_pos _).le (exp_pos _).le⟩
  have hx : 0 < v x := v.val.pos h
  rw [← log_le_iff_le_exp (rpow_pos_of_pos hx _),← log_le_iff_le_exp hx,log_rpow hx]
  constructor
  · field_simp
  · rw [one_div,inv_mul_le_iff₀ hd,mul_neg]
end RichCircles.Cuts.Arithmetic
end
