module
public import ActualTheorem

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Reduction.Model
variable (M : Reduction.Model G) (d : Index M.K → ℝ)
def scaled (v : Index M.K) (s : ℝ) :=
  min (G.inc.E fun e => bit (s < M.order v e / d v))
      (G.inc.E fun e => bit (M.order v e / d v ≤ s))

theorem level (hd : ∀ v, 0 < d v) (v : Index M.K) (s : ℝ) :
    M.scaled d v s = M.f v (d v*s) := by
  unfold scaled f
  rw [mul_comm]
  simp only [lt_div_iff₀ (hd v),div_le_iff₀ (hd v)]

/-- Move any positive multiplicity from the logarithm to its weight.
The substitution is performed before summing over the active places. -/
theorem weighted (hd : ∀ v, 0 < d v) (g : ℝ → ℝ) :
    (weights M.primes).E (fun v => d v * ∫ s, g (M.scaled d v s)) =
      (weights M.primes).E (fun v => ∫ s, g (M.f v s)) := by
  apply Mass.cong
  intro v
  simp_rw [M.level d hd]
  rw [Measure.integral_comp_mul_left (fun s => g (M.f v s)) (d v),
      abs_of_pos (inv_pos.mpr (hd v)),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (hd v).ne',one_mul]

theorem bothIntegrals (hd : ∀ v, 0 < d v) :
    (weights M.primes).E (fun v => d v * ∫ s, M.scaled d v s) = M.S ∧
    (weights M.primes).E (fun v => d v * ∫ s, M.scaled d v s ^ 2) = M.F :=
  ⟨M.weighted d hd id, M.weighted d hd (fun x => x^2)⟩
end Reduction.Model

end RichCircles.Cuts.Arithmetic
end
