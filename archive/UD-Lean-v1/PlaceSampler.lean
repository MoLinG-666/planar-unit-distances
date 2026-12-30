module
public import PlacePaths

/-! The centre may include the choice of side. Sample two incident
edges independently, then delete equal jumps without renormalizing. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical
variable {I E K : Type*}

def Mass.mix [Fintype E] (p : Mass I) (r : I → Mass E) : Mass E where
  set := univ
  w e := p.E fun i => if e ∈ (r i).set then (r i).w e else 0
  pos e := p.nn fun i => by split; exact (r i).pos e; exact le_rfl

lemma Mass.mix_E [Fintype E] (p : Mass I) (r : I → Mass E) (f : E → ℝ) :
    (p.mix r).E f = p.E (fun i => (r i).E f) := by
  change (∑ e : E, p.E (fun i => if e ∈ (r i).set then (r i).w e else 0) * f e) = _
  simp only [Mass.E,sum_mul,mul_assoc,ite_mul,zero_mul,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [mul_sum]

def Mass.pair (p : Mass E) : Mass (E × E) where
  set := p.set ×ˢ p.set
  w e := p.w e.1 * p.w e.2
  pos _ := mul_nonneg (p.pos _) (p.pos _)

lemma Mass.pair_E (p : Mass E) (f : E × E → ℝ) :
    p.pair.E f = p.E (fun e => p.E (fun g => f (e,g))) := by
  simp only [Mass.E,Mass.pair,sum_product,mul_sum,mul_assoc]

def Mass.keep (p : Mass E) (A : E → Prop) : Mass (Subtype A) where
  set := p.set.subtype A
  w e := p.w e.val
  pos _ := p.pos _

theorem Mass.keep_le (p : Mass E) (A : E → Prop) (f : E → ℝ) (h : ∀ i, 0 ≤ f i) :
    (p.keep A).E (fun i => f i.val) ≤ p.E f := by
  unfold Mass.E keep
  dsimp
  rw [sum_subtype_eq_sum_filter (fun i => p.w i * f i)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_nonneg (p.pos i) (h i)

namespace Arithmetic
variable [Field K] [Fintype E]

structure Sampler (K I E : Type*) [Field K] where
  d : E → K
  nz : ∀ e, d e ≠ 0
  centers : Mass I
  one : centers.total = 1
  star : I → Mass E
  normalized : ∀ i, (star i).total = 1

namespace Sampler
variable (B : Sampler K I E)
def edges := B.centers.mix B.star
def joint := B.centers.mix fun i => (B.star i).pair
def distinct (i : E × E) := B.d i.1 ≠ B.d i.2
abbrev Path := Subtype B.distinct
def paths : Mass B.Path := B.joint.keep B.distinct

lemma unit : B.edges.total = 1 := by
  unfold Mass.total edges
  rw [Mass.mix_E]
  change B.centers.E (fun i => (B.star i).total) = 1
  simp_rw [B.normalized]
  exact B.one

lemma first (f : E → ℝ) : B.joint.E (fun i => f i.1) = B.edges.E f := by
  unfold joint edges
  rw [Mass.mix_E,Mass.mix_E]
  apply B.centers.cong
  intro i
  rw [Mass.pair_E]
  apply Mass.cong
  intro e
  dsimp
  rw [Mass.const,B.normalized,mul_one]

lemma second (f : E → ℝ) : B.joint.E (fun i => f i.2) = B.edges.E f := by
  unfold joint edges
  rw [Mass.mix_E,Mass.mix_E]
  apply B.centers.cong
  intro i
  rw [Mass.pair_E]
  dsimp
  rw [Mass.const,B.normalized,mul_one]

lemma subprob : B.paths.total ≤ 1 := by
  have h := B.joint.keep_le B.distinct (fun _ => 1) (fun _ => zero_le_one)
  exact h.trans_eq ((B.first (fun _ => 1)).trans B.unit)

lemma first_le (f : E → ℝ) (h : ∀ e, 0 ≤ f e) :
    B.paths.E (fun i => f i.val.1) ≤ B.edges.E f :=
  (B.joint.keep_le B.distinct _ (fun i => h i.1)).trans_eq (B.first f)

lemma second_le (f : E → ℝ) (h : ∀ e, 0 ≤ f e) :
    B.paths.E (fun i => f i.val.2) ≤ B.edges.E f :=
  (B.joint.keep_le B.distinct _ (fun i => h i.2)).trans_eq (B.second f)

open Real NumberField
variable [NumberField K]
def order (v : Index K) (e : E) := -log ((md v).ab (B.d e))
def ord (v : Index K) := B.edges.push (B.order v)
lemma ord_one (v : Index K) : (B.ord v).total = 1 :=
  (B.edges.push_total (B.order v)).trans B.unit

def jump (v : Index K) (i : B.Path) : Jump :=
  (md v).jump (B.nz i.val.1) (B.nz i.val.2) i.property

def elements := univ.image B.d ∪ univ.image (fun i : B.Path => B.d i.val.1 - B.d i.val.2)
def primes := active B.elements
def weight := weights B.primes

lemma edgeCover (e : E) : Covers B.primes (B.d e) :=
  covers (mem_union_left _ (mem_image_of_mem B.d (mem_univ e))) (B.nz e)

theorem formula (i : B.Path) : B.weight.E (fun v => (B.jump v i).base) = 0 := by
  have hn := sub_ne_zero.mpr (show B.d i.val.1 ≠ B.d i.val.2 from i.property)
  have hs : Covers B.primes (B.d i.val.1 - B.d i.val.2) :=
    covers (mem_union_right _ (mem_image_of_mem (fun j : B.Path => B.d j.val.1-B.d j.val.2)
      (mem_univ i))) hn
  exact pathFormula B.weight md (B.nz _) (B.nz _) i.property
    (normalizedProduct _ (B.nz _) (B.edgeCover _))
    (normalizedProduct _ (B.nz _) (B.edgeCover _)) (normalizedProduct _ hn hs)

theorem disappears (v : FinitePlace K) (hv : v ∉ B.primes) (s : ℝ) :
    minority (B.ord (.inr v)) s = 0 := by
  have h (e : E) : B.order (.inr v) e = 0 := by
    change -log (v (B.d e)) = 0
    rw [B.edgeCover e v hv,log_one,neg_zero]
  simp only [minority,above,cdf,ord,Mass.push_E,h,Mass.const,B.unit,mul_one]
  rcases lt_or_ge s 0 with k|k
  · rw [bit_of k,bit_not k.not_ge]; norm_num
  · rw [bit_not k.not_gt,bit_of k]; norm_num

end Sampler
end Arithmetic
end RichCircles.Cuts
end
