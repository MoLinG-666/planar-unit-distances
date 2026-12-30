module
public import QuantVectorWalk

/-! Greedy selection of directions. Instead of keeping a convex combination
at each point, the invariant records its consequence for every linear test.
The squared norm decrease pays for the added directional contribution. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace
variable {P Q H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {t : ℝ} {r X : P → H} {D : Finset H}

structure Dictionary (r X : P → H) (D : Finset H) (t : ℝ) : Prop where
  zero : 0 ∈ D
  unit : ∀ z ∈ D, ‖z‖ ≤ 1
  len : ∀ x, ‖X x‖ ≤ ‖r x‖
  budget : ∀ (w : H) (a : ℝ), (∀ z ∈ D, ⟪w,z⟫ ≤ a) → ∀ x,
    ‖r x‖ * ⟪w,r x - X x⟫ ≤ t * (‖r x‖^2 - ‖X x‖^2) * a

lemma initial (r : P → H) (t : ℝ) : Dictionary r r {0} t :=
  ⟨mem_singleton_self _,by simp,fun _ => le_rfl,by simp⟩

lemma Dictionary.dual (d : Dictionary r X D t) (ht : 0 < t) (w : H) (a : ℝ)
    (h : ∀ z ∈ D, ⟪w,z⟫ ≤ a) (x : P) : ⟪w,r x - X x⟫ ≤ (t * ‖r x‖) * a := by
  have ha : 0 ≤ a := by simpa using h _ d.zero
  by_cases hz : r x = 0
  · have z : X x = 0 := norm_le_zero_iff.mp (by simpa [hz] using d.len x)
    simp [hz,z]
  have hp := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_left _ hp
  refine (d.budget w a h x).trans ?_
  nlinarith only [mul_nonneg (mul_pos ht hp).le ha,
    mul_nonneg (mul_nonneg ht.le (sq_nonneg ‖X x‖)) ha]

/-- One update along the normalized residual of the pivot point. -/
lemma update (d : Dictionary r X D t) (ht : 0 < t) (y : P) :
    ∃ Z : P → H, ∃ D' : Finset H, D'.card ≤ D.card + 1 ∧ Dictionary r Z D' t ∧
      ∀ x, ‖Z x‖^2 ≤ ‖X x‖^2 - (1/t^2) * gain r X t x y := by
  let z := ‖r y‖⁻¹ • X y
  have hz : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖r y‖⁻¹)]
    by_cases h0 : r y = 0
    · simp [h0]
    exact (mul_le_mul_of_nonneg_left (d.len y) (by positivity : 0 ≤ ‖r y‖⁻¹)).trans_eq
      (inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne')
  let Z (x : P) := if hit r X t x y then X x - (‖r x‖/t) • z else X x
  have save (x : P) (hx : hit r X t x y) : ‖Z x‖^2 ≤ ‖X x‖^2 - (‖r x‖/t)^2 := by
    have hp : 0 < ‖r y‖ := by
      by_contra! h0
      have h1 := norm_le_zero_iff.mp h0
      have h2 := norm_le_zero_iff.mp ((d.len y).trans h0)
      simpa [h1,h2] using hx.2
    have hu : ‖r x‖/t ≤ ⟪X x,z⟫ := by
      unfold z
      rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hp,div_mul_eq_mul_div]
      exact hx.2.le
    have hp' : 0 ≤ ‖r x‖/t := by positivity
    have hz' : ‖(‖r x‖/t) • z‖ ≤ ‖r x‖/t := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp']
      exact mul_le_of_le_one_right hp' hz
    unfold Z
    rw [ite_eq_left hx,norm_sub_sq_real,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hu hp',pow_le_pow_left₀ (norm_nonneg _) hz' 2]
  refine ⟨Z,insert z D,card_insert_le _ _,⟨mem_insert_of_mem d.zero,?_,?_,?_⟩,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hz
    · exact d.unit w hw
  · intro x
    by_cases hx : hit r X t x y
    · apply le_trans _ (d.len x)
      nlinarith only [save x hx,sq_nonneg (‖r x‖ / t),norm_nonneg (Z x),norm_nonneg (X x)]
    simpa only [Z,ite_eq_right hx] using d.len x
  · intro w a h x
    have old := d.budget w a (fun u hu => h u (mem_insert_of_mem hu)) x
    by_cases hx : hit r X t x y
    · have ha : 0 ≤ a := by simpa using h 0 (mem_insert_of_mem d.zero)
      have de : t * (‖r x‖/t)^2 ≤ t * (‖X x‖^2 - ‖Z x‖^2) :=
        mul_le_mul_of_nonneg_left (by linarith only [save x hx]) ht.le
      have charge : ‖r x‖ * (‖r x‖/t) = t * (‖r x‖/t)^2 := by field_simp
      have hu := mul_le_mul_of_nonneg_left (h _ (mem_insert_self z D))
        (by positivity : 0 ≤ ‖r x‖ * (‖r x‖/t))
      rw [show r x - Z x = r x - X x + (‖r x‖/t) • z by
        rw [show Z x = _ from ite_eq_left hx]; abel,
        inner_add_right,real_inner_smul_right]
      linarith only [old,hu,mul_le_mul_of_nonneg_right de ha,congrArg (· * a) charge]
    simpa only [Z,ite_eq_right hx] using old
  · intro x
    by_cases hx : hit r X t x y
    · rw [gain,ite_eq_left hx,show 1/t^2 * ‖r x‖^2 = (‖r x‖/t)^2 by ring]
      exact save x hx
    simp [Z,gain,hx]

variable [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)

theorem directions {N k : ℝ} (hn : 0 < N) (hk : 0 < k)
    (hp : N/k^4 ≤ G.dP) (hq : 2 ≤ G.dQ) (np : (Fintype.card P : ℝ) ≤ N)
    (r : P → H) (t : ℝ) (ht : 0 < t) :
    ∃ X : P → H, ∃ D : Finset H, (D.card : ℝ) ≤ k^4*t^3 + 2 ∧ Dictionary r X D t ∧
      cost G X ≤ energy G r / G.dQ + 2 * (energy G r / t) := by
  let δ := energy G r / (k^4*t^3)
  let M := ⌊k^4*t^3⌋₊ + 1
  have hm : (M : ℝ) ≤ k^4*t^3+1 := by
    simp only [M,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  by_contra! stop
  have loop (n : ℕ) (hn' : n ≤ M) :
      ∃ X : P → H, ∃ D : Finset H, D.card ≤ n+1 ∧ Dictionary r X D t ∧
        (n = 0 ∧ energy G X = energy G r ∨ energy G X + n*δ < energy G r) := by
    induction n with
    | zero => exact ⟨r,{0},by simp,initial _ _,Or.inl ⟨rfl,rfl⟩⟩
    | succ n ih =>
      obtain ⟨X,D,hD,d,he⟩ := ih (by omega)
      have hs : (D.card : ℝ) ≤ k^4*t^3+2 :=
        (Nat.cast_le.mpr (hD.trans hn')).trans (by linarith only [hm])
      obtain ⟨y,hy⟩ := pivot G hn hk hp hq np r X d.len t ht (stop X D hs d)
      obtain ⟨Z,D',hd,d',hZ⟩ := update d ht y
      have h := G.μ.mono hZ
      rw [Law.sub,Law.scale] at h
      have drop : energy G Z < energy G X - δ := by
        refine h.trans_lt (sub_lt_sub_left ?_ _)
        rw [show δ = 1/t^2 * (energy G r / (k^4*t)) by unfold δ; ring]
        exact mul_lt_mul_of_pos_left hy (by positivity)
      refine ⟨Z,D',by omega,d',Or.inr ?_⟩
      rw [Nat.cast_succ]
      rcases he with ⟨rfl,he⟩|he
      · simp only [Nat.cast_zero,zero_add,one_mul]
        linarith only [drop,he]
      · linarith only [drop,he]
  obtain ⟨X,D,_,_,he⟩ := loop M le_rfl
  have hg : k^4*t^3 ≤ (M : ℝ) := by
    simpa only [M,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (k^4*t^3)).le
  have hnX : 0 ≤ energy G X := G.μ.nonneg fun _ => sq_nonneg _
  have hnr : 0 ≤ energy G r := G.μ.nonneg fun _ => sq_nonneg _
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hEq : k^4*t^3 * δ = energy G r := by unfold δ; field_simp
  have hlt := he.resolve_left (fun he => Nat.succ_ne_zero _ he.1)
  linarith only [hlt,hEq,hnX,mul_le_mul_of_nonneg_right hg hδ]

end RichCircles.Quant.Vector
end
