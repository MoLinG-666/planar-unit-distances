module
public import QPathIncident

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Paths
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 850000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)

open ActualGrid

def A (F : Test P Q) := ∫ s in fullWindow m.layout π v, avg m.layout π v F s
def sg (x : P) (q : Q) (y : P) : Test P Q := fun t b =>
  (1-2*bit (event b (x,q))) * phi t x y

lemma A_add (F H : Test P Q) :
    A m π v (fun t b => F t b + H t b) = A m π v F + A m π v H := by
  unfold A
  rw [← integral_add (avg_int _ _ _ _) (avg_int _ _ _ _)]
  simp only [avg,Mass.add]

lemma A_sub (F H : Test P Q) :
    A m π v (fun t b => F t b - H t b) = A m π v F - A m π v H := by
  unfold A
  rw [← integral_sub (avg_int _ _ _ _) (avg_int _ _ _ _)]
  simp only [avg,Mass.sub]

lemma A_mul (k : ℝ) (F : Test P Q) :
    A m π v (fun t b => k * F t b) = k * A m π v F := by
  simp only [A,avg,Mass.mul,integral_const_mul]

lemma A_mono {F H : Test P Q} (h : ∀ t b, F t b ≤ H t b) :
    A m π v F ≤ A m π v H := by
  apply setIntegral_mono (avg_int _ _ _ _) (avg_int _ _ _ _)
  exact fun _ => Mass.mono _ fun _ => h _ _

lemma A_law {T : Type} [Fintype T] (p : Law T) (F : T → Test P Q) :
    A m π v (fun t b => p.E (fun i => F i t b)) = p.E (fun i => A m π v (F i)) := by
  unfold A
  rw [←law_int _ _ (fun i => avg m.layout π v (F i)) (fun i => avg_int _ _ _ _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => swapLaw _ p (fun t i => F i t (bits m.layout π v s))

lemma A_abs (F : Test P Q) :
    |A m π v F| ≤ A m π v (fun t b => |F t b|) := by
  rw [abs_le]
  refine ⟨?_,A_mono m π v (fun _ _ => le_abs_self _)⟩
  rw [←neg_one_mul, ←A_mul]
  exact A_mono m π v (fun _ _ => by rw [neg_one_mul]; exact neg_abs_le _)

end RichCircles.Quant.Paths
end
