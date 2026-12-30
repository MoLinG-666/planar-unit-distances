module
public import PlaceLabels

/-! The same field-valued path supplies the jumps for both kinds of place. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory NumberField Real Filter
open scoped Classical

def flat : Kernel where
  r := min
  c := min
  mean := 0
  width := 0
  cost := 0
  tail := 0
  rn := by simp
  cn := by simp
  ru := fun t x => ⟨min_le_left _ _, by simp⟩
  cu := fun t x => ⟨min_le_left _ _, by simp⟩
  left t x h := by rw [add_zero] at h; rw [min_eq_left h]; linarith
  right t x h := by rw [add_zero] at h; rw [min_eq_right h]; linarith

def exactCharts : Charts flat := ⟨ideal,ideal⟩

variable {K V : Type*} [Field K] [NumberField K] {z w : V → K} {x q y : V} {j : Jump}

structure Dist (v : Index K) (z w : V → K) (x q y : V) (j : Jump) : Prop where
  za : (md v).ab (z x-z q) = exp (-j.a)
  zb : (md v).ab (z y-z q) = exp (-j.b)
  zu : (md v).ab (z x-z y) = exp (-j.u)
  wa : (md v).ab (w x-w q) = exp j.a
  wb : (md v).ab (w y-w q) = exp j.b
  wd : (md v).ab (w x-w y) = exp j.d

theorem distances (v : Index K) {p r : K} (hp : p ≠ 0) (hr : r ≠ 0) (hn : p ≠ r)
    (zx : z x-z q = p) (zy : z y-z q = r) (wx : w x-w q = p⁻¹) (wy : w y-w q = r⁻¹) :
    Dist v z w x q y ((md v).jump hp hr hn) := by
  let A := (md v).ab
  have h1 : z x-z y = p-r := by rw [← zx,← zy]; ring
  have h2 : w x-w y = p⁻¹-r⁻¹ := by rw [← wx,← wy]; ring
  have h3 : p⁻¹ ≠ r⁻¹ := fun h => hn (inv_injective h)
  have inv (a : K) (h : a ≠ 0) : A a⁻¹ = exp (-log (A a)) := by
    rw [map_inv₀,exp_neg,exp_log (A.pos h)]
  constructor
  · rw [zx]; exact (congrArg exp (neg_neg (log (A p))) |>.trans (exp_log (A.pos hp))).symm
  · rw [zy]; exact (congrArg exp (neg_neg (log (A r))) |>.trans (exp_log (A.pos hr))).symm
  · rw [h1]; exact (congrArg exp (neg_neg (log (A (p-r)))) |>.trans
      (exp_log (A.pos (sub_ne_zero.mpr hn)))).symm
  · rw [wx]; exact inv p hp
  · rw [wy]; exact inv r hr
  · rw [h2]; exact (exp_log (A.pos (sub_ne_zero.mpr h3))).symm

theorem Dist.embedded {v : InfinitePlace K} (D : Dist (.inl v) z w x q y j) :
    Squares.Distances (v.embedding ∘ z) (v.embedding ∘ w) x q y j := by
  constructor <;> simp only [Function.comp_apply,← map_sub,InfinitePlace.norm_embedding_eq]
  · exact D.za
  · exact D.zb
  · exact D.zu
  · exact D.wa
  · exact D.wb
  · exact D.wd

variable {v : FinitePlace K}

def score (v : FinitePlace K) (z : V → K) (x q y : V) (s : ℝ) :=
  Walk.pathScore (cell v z s x) (cell v z s q) (cell v z s y)

lemma score_eq (v : FinitePlace K) (z : V → K) (x q y : V) (s : ℝ) :
    score v z x q y s = bit (cell v z s x = cell v z s y) -
    (1/2)*(bit (cell v z s x = cell v z s q) + bit (cell v z s y = cell v z s q)) := by
  have eq (a b : V → Bool) : Walk.eqScore a b = bit (a=b) := rfl
  simp only [score,Walk.pathScore,eq,eq_comm (a := cell v z s q) (b := cell v z s y)]

lemma rtest {a : ℝ} (h : (md (.inr v)).ab (z x-z y) = exp (-a)) (s : ℝ) :
    cell v z s x = cell v z s y ↔ s ≤ a := by
  change v (z x-z y) = _ at h
  rw [cell_iff,h,exp_le_exp,neg_le_neg_iff]

lemma ctest {a : ℝ} (h : (md (.inr v)).ab (w x-w y) = exp a) (s : ℝ) :
    cell v w (-s) x = cell v w (-s) y ↔ a ≤ s := by
  change v (w x-w y) = _ at h
  rw [cell_iff,h,neg_neg,exp_le_exp]

namespace Dist
variable (D : Dist (.inr v) z w x q y j)
include D

theorem double (s : ℝ) :
    bit (cell v z s x = cell v z s y ∧ cell v w (-s) x = cell v w (-s) y) =
      j.possible 0 s := by
  rw [rtest D.zu,ctest D.wd,Jump.possible,sub_zero,add_zero,and_comm]

theorem rowScore : score v z x q y =ᵐ[volume] exactCharts.R j := by
  filter_upwards [avoid j.a,avoid j.b,avoid j.u] with s ha hb hu
  rw [score_eq,rtest D.za,rtest D.zb,rtest D.zu,le_iff_lt_or_eq,or_iff_left hu,
    le_iff_lt_or_eq,or_iff_left ha,le_iff_lt_or_eq,or_iff_left hb]
  simp only [exactCharts,Charts.R,Primitive.tri,ideal,delta]
  ring

theorem colScore : (fun s => score v w x q y (-s)) = exactCharts.W j := by
  funext s
  have cp (a : ℝ) : bit (a ≤ s) = 1 - bit (s < a) := by
    rcases lt_or_ge s a with h|h
    · rw [bit_of h,bit_not h.not_ge]; ring
    · rw [bit_not h.not_gt,bit_of h]; ring
  rw [score_eq,ctest D.wa,ctest D.wb,ctest D.wd,cp,cp,cp]
  simp only [exactCharts,Charts.W,Primitive.tri,ideal,delta]
  ring

theorem allCuts : ∀ᵐ s ∂volume, ∀ t : ℝ,
    choose t (score v z x q y) (fun r => score v w x q y (-r)) s =
      choose t (exactCharts.R j) (exactCharts.W j) s := by
  filter_upwards [D.rowScore] with s hs t
  rw [D.colScore,choose,choose,hs]

theorem uniform (hc : j.c = 0) (t : ℝ) :
    (∫ s, choose t (score v z x q y) (fun r => score v w x q y (-r)) s) +
      j.gain t ≤ j.base := by
  have he := integral_congr_ae (D.allCuts.mono fun _ h => h t)
  rw [he,(exactCharts.single j t).2]
  simpa only [hc,show flat.cost = 0 from rfl,mul_zero,add_zero] using j.uniform flat t
end Dist
end RichCircles.Cuts.Arithmetic
end
