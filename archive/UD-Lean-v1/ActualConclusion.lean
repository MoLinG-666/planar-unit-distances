module
public import ActualStage

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open Topology
namespace Reduction.Model
variable (M : Reduction.Model G)
def order (v : Index M.K) (e : P × Q) :=
  -Real.log ((md v).ab (M.layout.z e.1-M.layout.u e.2))
def f (v : Index M.K) (s : ℝ) :=
  min (G.inc.E fun e => bit (s < M.order v e))
    (G.inc.E fun e => bit (M.order v e ≤ s))
/-- This finite support depends only on the graph and its coordinates. -/
def primes := (M.layout.sampler (Partition.start Q)).primes
def S := (weights M.primes).E fun v => ∫ s, M.f v s
def F := (weights M.primes).E fun v => ∫ s, M.f v s ^ 2

theorem inactive (v : NumberField.FinitePlace M.K) (h : v ∉ M.primes) (s : ℝ) :
    M.f (.inr v) s = 0 :=
  (M.layout.edgeMinority (Partition.start Q) (.inr v) s).symm.trans
    ((M.layout.sampler (Partition.start Q)).disappears v h s)

theorem integrals (v : Index M.K) :
    Integrable (M.f v) ∧ Integrable (fun s => M.f v s ^ 2) := by
  let B := M.layout.sampler (Partition.start Q)
  have e : M.f v = minority (B.ord v) := funext fun s =>
    (M.layout.edgeMinority (Partition.start Q) v s).symm
  obtain ⟨q⟩ := coreExists (τ := 1/2) (B.ord_one v) (by norm_num) le_rfl
  rw [e]
  exact ⟨q.integrable (B.ord_one v),q.square (B.ord_one v)⟩
end Reduction.Model


namespace Pick.Accurate
variable {γ δ H α β : ℝ} (a : Accurate G γ δ) (l : Large H γ)
    (h : Maximal G.edge α β γ) (M : Reduction.Model G)
theorem sameS : (a.stage l h M).input.S = M.S := rfl
theorem sameF : (a.stage l h M).input.F = M.F := rfl
end Pick.Accurate

namespace Pick.Run
variable {b : ℝ} (r : Run b) (M : r.Models)

theorem separated (r : Run b) : ∃ Y : r.Models, ∀ n, (Y n).separated := by
  have h (n : ℕ) : ∃ y : Reduction.Model (r.G n), y.separated :=
    Reduction.realizeBoth (r.j n).z (r.j n).u (r.j n).injZ (r.j n).injU (r.j n).edge
  choose y z using h
  exact ⟨y,z⟩

theorem assertionA :
    Tendsto (fun n => (M n).S) atTop atTop ∧
    Tendsto (fun n => (M n).F / (M n).S) atTop (𝓝 0) := by
  obtain ⟨H,l⟩ := existsLarge (gamma0 r.hb)
  obtain ⟨off,d,hd,ha⟩ := r.accuracy
  rw [←tendsto_add_atTop_iff_nat off,←tendsto_add_atTop_iff_nat (f := fun n => (M n).F/(M n).S) off]
  let g := r.proof M ha l hd
  have es (n : ℕ) : (g.stage n).input.S = (M (n+off)).S :=
    (ha n).sameS l ((r.j (n+off)).maxGraph r.hb) _
  have ef (n : ℕ) : (g.stage n).input.F = (M (n+off)).F :=
    (ha n).sameF l ((r.j (n+off)).maxGraph r.hb) _
  exact ⟨g.assertionA.1.congr' (Eventually.of_forall es),
    g.assertionA.2.congr' (Eventually.of_forall (fun n => congrArg₂ (· / ·) (ef n) (es n)))⟩

/-- The partition and all quantile windows are chosen before ε and the cuts. -/
theorem uniform :
    ∃ (off : ℕ) (d : ℕ → ℝ) (H : ℝ)
      (ha : ∀ n, Accurate (r.G (n+off)) (gamma b) (d n)) (l : Large H (gamma b)),
      Tendsto d atTop (𝓝 0) ∧
      let s := r.steps M ha l
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : Index (s n).K → ℝ,
      (∀ v, ((s n).input.sys.atV v).p.center (t v)) →
      (1/2)*(s n).input.sys.weight.E (fun v => ((s n).input.sys.atV v).gap (t v)) +
        (s n).input.sys.weight.E (fun v => ((s n).input.sys.atV v).p.gain (t v)) ≤
        ε*(s n).input.S := by
  obtain ⟨H,l⟩ := existsLarge (gamma0 r.hb)
  obtain ⟨off,d,hd,ha⟩ := r.accuracy
  exact ⟨off,d,H,ha,l,hd,(r.proof M ha l hd).uniform⟩
end Pick.Run

end RichCircles.Cuts.Arithmetic
end
