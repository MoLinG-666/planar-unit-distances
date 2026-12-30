module

public import RichCircles.WalkClasses
public import RichCircles.WalkCorrelation
public import RichCircles.WalkLog

/-! Refining by one bit. The potential on endpoint pairs is a function
of the old labels before the new bit is introduced. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Real (log)
variable {P Q : Type*}

namespace Partition
variable (π : Partition Q) (κ : Law Q) (b : Q → Bool)

def pull (F : π.Label → π.Label → ℝ) (z : Q × Q) := F (π.tag z.1) (π.tag z.2)
def pairBit (z : Q × Q) := π.r κ b z.1 * π.r κ b z.2

lemma pairBound (z : Q × Q) : |π.pairBit κ b z| ≤ 1 := by
  rw [pairBit,abs_mul]
  exact (mul_le_mul_of_nonneg_right (π.rBound κ b z.1) (abs_nonneg _)).trans
    ((one_mul _).trans_le (π.rBound κ b z.2))

/-- Product-measure cancellation. For fixed first endpoint, the previous
potential is a class function of the second endpoint. -/
lemma cancel (F : π.Label → π.Label → ℝ) :
    (κ.prod κ).E (fun z => π.pull F z * π.pairBit κ b z) = 0 := by
  rw [Law.prodEval,← κ.const 0]
  apply κ.congr
  intro a
  have hh := π.orthogonal κ _ (bitAbs b) (fun j => F (π.tag a) j * π.r κ b a)
  simpa only [pull,pairBit,r,mul_assoc] using hh

def update (δ : ℝ) (F : π.Label → π.Label → ℝ) :
    (π.splitBy b).Label → (π.splitBy b).Label → ℝ :=
  fun i j => F i.1 j.1 * (1 + η δ * (π.bitValue κ b i * π.bitValue κ b j))

lemma update_eq (δ : ℝ) (F : π.Label → π.Label → ℝ) (z : Q × Q) :
    (π.splitBy b).pull (π.update κ b δ F) z =
      π.pull F z * (1 + η δ * π.pairBit κ b z) := rfl

lemma preserve (δ : ℝ) (F : π.Label → π.Label → ℝ) :
    (κ.prod κ).E ((π.splitBy b).pull (π.update κ b δ F)) = (κ.prod κ).E (π.pull F) := by
  calc
    _ = (κ.prod κ).E (fun z => π.pull F z + η δ * (π.pull F z * π.pairBit κ b z)) := by
      apply Law.congr
      intro z
      rw [π.update_eq]
      ring
    _ = _ := by rw [Law.add,Law.scale,π.cancel, mul_zero, add_zero]

end Partition

namespace Graph
variable [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)

/-- Universal control of the average error. No grid occurs in this definition. -/
def Good (δ : ℝ) (π : Partition Q) : Prop :=
  ∀ g : P → ℝ, (∀ x, |g x| ≤ 1) → π.error G.κ (G.m g) ≤ 2 * δ

def State (δ : ℝ) (n : ℕ) (π : Partition Q) : Prop :=
  π.size = 2 ^ n ∧ ∃ F : π.Label → π.Label → ℝ, (∀ z, 0 < π.pull F z) ∧
    (G.κ.prod G.κ).E (π.pull F) = 1 ∧
    (n : ℝ) * (δ ^ 8 / 8) ≤ G.repaired.E (fun z => log (π.pull F z))

lemma initial (δ : ℝ) : G.State δ 0 (Partition.start Q) := by
  refine ⟨?_, fun _ _ => 1, fun _ => zero_lt_one, Law.const _ _, ?_⟩
  · change Fintype.card Unit = 2 ^ (0 : ℕ)
    simp
  · simp [Partition.pull,Law.const]

variable {δ : ℝ} {n : ℕ} {π : Partition Q}

lemma stateBound (hd : 0 < δ) (st : G.State δ n π) :
    (n : ℝ) ≤ 8 / δ^8 * log (G.K + 1) := by
  obtain ⟨_,F,hf,havg,hgain⟩ := st
  have hF : G.repaired.E (π.pull F) ≤ G.K + 1 := by
    have hh := G.domination _ (fun z => (hf z).le)
    rw [havg,mul_one] at hh
    linarith only [hh,G.rhoOne]
  have hh := hgain.trans (G.repaired.logUpper hf (by linarith [G.K_ge]) hF)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hh]

lemma refineStep (hd : 0 < δ) (hu : δ < 1/2) (rep : 1 / G.dQ ≤ δ^4 / 4)
    (st : G.State δ n π) (bad : ¬ G.Good δ π) :
    ∃ b : Q → Bool, G.State δ (n+1) (π.splitBy b) := by
  unfold Good at bad
  push Not at bad
  obtain ⟨g,hg,err⟩ := bad
  have hm (q : Q) : |G.m g q| ≤ 1 := (G.points q).absBound hg
  let b := π.cut G.κ (G.m g)
  have witness : δ < G.κ.E (fun q => π.r G.κ b q * G.m g q) := by
    unfold b
    linarith only [err,π.cutGain G.κ (G.m g) hm]
  have hcorr : 3 * δ^4 / 4 ≤ G.repaired.E (π.pairBit G.κ b) :=
    le_trans (by linarith only [rep])
      (G.walkCorrelation hd (π.r G.κ b) (π.rBound G.κ b) g hg witness)
  have gain := logGain G.repaired hd hu _ (π.pairBound G.κ b) hcorr
  obtain ⟨sz,F,hf,mean,prev⟩ := st
  have hfac (z : Q × Q) := factorPos hd hu (π.pairBound G.κ b z)
  refine ⟨b,?_,π.update G.κ b δ F,?_,(π.preserve G.κ b δ F).trans mean,?_⟩
  · rw [π.splitSize,sz,pow_succ]
  · intro z
    rw [π.update_eq]
    exact mul_pos (hf z) (hfac z)
  · have id (z : Q × Q) :
        log ((π.splitBy b).pull (π.update G.κ b δ F) z) =
        log (π.pull F z) + log (1 + η δ * π.pairBit G.κ b z) := by
      rw [π.update_eq,Real.log_mul (hf z).ne' (hfac z).ne']
    simp_rw [id]
    rw [Law.add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add prev gain

end Graph
end RichCircles.Walk
end
