module
public import QTestsCover
public import QTestsShift

/-! Integrate the two cover bounds. The median band is paid only
at infinite places, so its normalized total is at most four shifts. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge
open MeasureTheory NumberField Paths Disc ActualGrid
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (v : Index m.K)

lemma site_cost :
    (∫ s in W m v, (sample m v false s).E (cost G)) ≤
      (∫ s in W m v, (sample m v true s).E (Tail.ell G)) + arch (4*shift) v := by
  have hf := sampled_int m v false (cost G)
  have hg := sampled_int m v true (Tail.ell G)
  cases v with
  | inr w =>
    rw [arch,add_zero]
    exact integral_mono_ae hf hg (ae_restrict_of_ae (finite m w))
  | inl w =>
    unfold W at hf hg ⊢
    rw [window] at hf hg ⊢
    have hm := lr m (Partition.start Q) (.inl w)
    refine shifted shift_pos hm.1 hm.2 hf hg (fun _ => Mass.nn _ Tail.ell_nn) ?_
      (before m w) (after m w)
    intro s
    exact (Mass.mono _ (cost_bound G)).trans_eq (by rw [Mass.const,sample_one,mul_one])

lemma total_cost :
    (samples m false).E (cost G) ≤ (samples m true).E (Tail.ell G) + 4*shift := by
  have t := (weights m.primes).mono (site_cost m)
  rw [Mass.add,archAverage] at t
  rwa [samples_E,samples_E]

lemma majority (s : ℝ) : sample m v true s = major m (Partition.start Q) v s := by
  simp only [sample,major,mid,ite_true]

lemma site_ell (h : Tail.High G) :
    (∫ s in W m v, (sample m v true s).E (Tail.ell G)) ≤
      8 * ((∫ s, m.f v s) + ∫ s in W m v, Tail.noise m (Partition.start Q) v s) := by
  have hf := (m.integrals v).1
  have hi : IntegrableOn (Tail.noise m (Partition.start Q) v) (W m v) := avg_int _ _ _ _
  have hh := integral_mono (sampled_int m v true (Tail.ell G))
    ((hf.integrableOn.add hi).const_mul 8) (fun s => by
      rw [majority]; exact Tail.ell_avg m (Partition.start Q) v h s)
  erw [integral_const_mul,integral_add hf.integrableOn hi] at hh
  have hf' := setIntegral_le_integral (s:=W m v) hf
    (Filter.Eventually.of_forall (Tail.f0 m v))
  linarith only [hh,hf']

lemma total_ell (h : Tail.High G) :
    (samples m true).E (Tail.ell G) ≤ 8*(m.S + 2.2) := by
  have hh := (weights m.primes).mono fun u => site_ell m u h
  rw [Mass.mul,Mass.add] at hh
  rw [samples_E]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (failures m.layout (Partition.start Q)) m.S) (by norm_num))

lemma S_nn : 0 ≤ m.S :=
  Mass.nn _ fun u => integral_nonneg (Tail.f0 m u)

lemma masked_bound (h : Tail.High G) :
    (samples m false).E (cost G) ≤ 35*(m.S+1) :=
  (total_cost m).trans ((add_le_add_left (total_ell m h) _).trans (mask_cost (S_nn m)).le)

end RichCircles.Quant.Tests
end
