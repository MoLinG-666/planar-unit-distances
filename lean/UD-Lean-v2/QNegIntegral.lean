module
public import QNegGrid

/-! Actual grid probabilities, arithmetic windows and the negative scores. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Neg
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q)

lemma small_total : ActualGrid.total l π (small G) ≤ S l π := by
  apply Mass.mono
  intro v
  have e : avg l π v (small G) = (l.sampler π).fraction v := by
    funext s
    simp only [avg,small,Mass.const,gridOne,mul_one,bit_event,
      (l.marginals π v s).1,(l.marginals π v s).2]
    rfl
  rw [e]
  exact setIntegral_le_integral (fraction_int l π v) (Filter.Eventually.of_forall fun s =>
    le_min (Mass.nn _ fun _ => bit_nn _) (Mass.nn _ fun _ => bit_nn _))

lemma gaps_total : ActualGrid.total l π (gaps G π) = centralEnergy l π := by
  simp only [ActualGrid.total,avg,gaps,gridsAt,parE,Mass.add,Mass.const,patterns_one,mul_one]
  rfl

lemma finite_misses (v : FinitePlace K) (s : ℝ) :
    avg l π (.inr v) (misses G) s = 0 := by
  simp only [avg,misses,gridsAt,parE,patterns,pure_E]
  rw [←G.inc.const 0]
  apply Layout.incCongr
  intro x q h
  have t := Arithmetic.edge v l.Z l.U (.inl x) (.inr q) (l.nz x q h) (l.reciprocal x q h) s
  apply bit_not
  intro k
  exact (not_le.mp (mt t.1.mpr k.1)).not_ge (not_le.mp (mt t.2.mpr k.2)).le

lemma ordinary_misses (v : InfinitePlace K) (s : ℝ) :
    avg l π (.inl v) (misses G) s =
      ((l.sampler π).ord (.inl v)).E (fun a => Moment.misses a s) := by
  let m := patterns (.inl v) l.Z s
  let n := patterns (.inl v) l.U (-s)
  rw [Sampler.ord,Mass.push_E,l.uniformEdge]
  unfold avg misses
  rw [swapLaw]
  apply Layout.incCongr
  intro x q h
  let t := (l.sampler π).order (.inl v) (x,q)
  have hp : 0 < v (l.z x-l.u q) := v.val.pos (l.nz _ _ h)
  have hz : ‖(v.embedding ∘ l.Z) (.inl x) - (v.embedding ∘ l.Z) (.inr q)‖ = Real.exp (-t) := by
    change ‖v.embedding (l.z x)-v.embedding (l.u q)‖ = Real.exp (- -Real.log (v (l.diff (x,q))))
    rw [← map_sub,InfinitePlace.norm_embedding_eq,neg_neg]
    simp only [Layout.diff,h,ite_true,Real.exp_log hp]
  have hw : ‖(v.embedding ∘ l.U) (.inl x) - (v.embedding ∘ l.U) (.inr q)‖ = Real.exp t := by
    change ‖v.embedding (l.w x)-v.embedding (l.b q)‖ = Real.exp (-Real.log (v (l.diff (x,q))))
    rw [← map_sub,InfinitePlace.norm_embedding_eq,l.reciprocal x q h,Real.exp_neg]
    simp only [Layout.diff,h,ite_true,Real.exp_log hp]
    exact map_inv₀ v.val _
  let R := fun i : PartitionBits (P ⊕ Q) => i (.inl x) = i (.inr q)
  have er : m.E (fun i => bit (R i)) = Squares.R t s := (agreeOrd _ _ _ _ _).trans (Squares.rowEq _ hz s)
  have ec : n.E (fun i => bit (R i)) = Squares.W t s := (agreeOrd _ _ _ _ _).trans (Squares.colEq _ hw s)
  change (parallel m n).E (fun i => bit (¬R i.1 ∧ ¬R i.2)) = Moment.misses t s
  rw [parHit m n (fun i => ¬R i) (fun i => ¬R i)]
  simp only [Edge.neg,Mass.sub,Mass.const,show m.total = 1 from patterns_one _ _ _,
      show n.total = 1 from patterns_one _ _ _,mul_one,er,ec]
  rfl

lemma misses_total : ActualGrid.total l π (misses G) ≤ 0.71 := by
  refine le_trans ?_ (archAverage (l.sampler π).primes 0.71).le
  apply Mass.mono
  intro u
  cases u with
  | inr v =>
    simp only [finite_misses,integral_zero]
    exact le_rfl
  | inl v =>
    let μ := (l.sampler π).ord (.inl v)
    let T := fullWindow l π (.inl v)
    have h : (∫ s in T, avg l π (.inl v) (misses G) s) =
        μ.E (fun a => ∫ s in T, Moment.misses a s) := by
      simp only [ordinary_misses,μ,Mass.E]
      rw [integral_finsetSum _ (f := fun a s => μ.w a * Moment.misses a s)
        (fun a _ => (Moment.misses_integral a).1.integrableOn.const_mul _)]
      exact sum_congr rfl fun _ _ => integral_const_mul _ _
    rw [h]
    refine le_trans ?_ (show μ.E (fun _ => 0.71) ≤ arch 0.71 (.inl v) from by
      rw [Mass.const,show μ.total=1 from Sampler.ord_one _ _,mul_one]; exact le_rfl)
    apply Mass.mono
    intro a
    exact (setIntegral_le_integral (Moment.misses_integral a).1
      (Filter.Eventually.of_forall fun s => (Moment.miss_bound a s).1)).trans (Moment.misses_integral a).2


lemma common_parameter (n : Test P Q) (hn : n = neg₁ G ∨ n = neg₂ G π)
    (α : ℝ) (ha : 0 ≤ α) :
    α*(ActualGrid.total l π n - 2*0.71 - 2*2.2) ≤ 2*S l π + α^2*centralEnergy l π := by
  have t := total_mono l π (F:=fun t b => α*n t b) (H:=fun t b =>
    2*small G t b + α^2*gaps G π t b + 2*α*misses G t b + 2*α*I G t b)
    (fun t b => grid G π t n b ha hn)
  rw [total_mul,total_add,total_add,total_add,total_mul,total_mul,total_mul,total_mul,gaps_total] at t
  linarith only [t,small_total l π,mul_le_mul_of_nonneg_left (misses_total l π) ha,
    mul_le_mul_of_nonneg_left (failures l π) ha]

lemma optimize {x M E : ℝ} (hE : 0 < E)
    (t : ∀ α : ℝ, 0 ≤ α → α*x ≤ 2*M + α^2*E) :
    x ≤ Real.sqrt (8*M*E) := by
  rcases le_or_gt x 0 with h|h
  · exact h.trans (Real.sqrt_nonneg _)
  have u := t (x/(2*E)) (by positivity)
  field_simp at u
  exact Real.le_sqrt_of_sq_le (by linarith only [u])

lemma score_bound (m : Reduction.Model G) (n : Test P Q) (hn : n = neg₁ G ∨ n = neg₂ G π) :
    ActualGrid.total m.layout π n ≤ Real.sqrt (8*m.S*centralEnergy m.layout π) + 2*0.71 + 2*2.2 := by
  have hE : 0 < centralEnergy m.layout π := (by norm_num : (0:ℝ) < 7.5/10^10).trans
    (central_energy m.layout π)
  have h := optimize hE (common_parameter m.layout π n hn)
  rw [S_model] at h
  linarith only [h]

theorem n1 (m : Reduction.Model G) (π : Partition Q) :
    ActualGrid.total m.layout π (neg₁ G) ≤
      Real.sqrt (8*m.S*centralEnergy m.layout π) + 2*0.71 + 2*2.2 :=
  score_bound π m _ (.inl rfl)

theorem n2 (m : Reduction.Model G) (π : Partition Q) :
    ActualGrid.total m.layout π (neg₂ G π) ≤
      Real.sqrt (8*m.S*centralEnergy m.layout π) + 2*0.71 + 2*2.2 :=
  score_bound π m _ (.inr rfl)

end RichCircles.Quant.Neg
end
