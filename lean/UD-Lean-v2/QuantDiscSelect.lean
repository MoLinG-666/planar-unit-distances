module
public import QuantDiscGroup

/-! Selecting a low-radius centre and a group at an infinite place. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open Cuts Finset
open scoped Classical

namespace GroupData
variable {Q X : Type*} (G : GroupData Q X)

lemma cnz (i : Q) : G.c i ≠ 0 := left_ne_zero_of_mul_eq_one (G.prod i)

/-- Reciprocal normalization preserves both incident equations. -/
def normalize (i : Q) : GroupData Q X where
  ν := G.ν
  p := G.p
  unit := G.unit
  norm := G.norm
  c j := G.c j / G.c i
  b j := G.c i * G.b j
  z j x := G.z j x / G.c i
  w j x := G.c i * G.w j x
  prod j := by
    rw [← mul_assoc, div_mul_cancel₀ _ (G.cnz i), G.prod]
  edge j x := by
    rw [←sub_div, ←mul_sub, ←mul_assoc, div_mul_cancel₀ _ (G.cnz i), G.edge]

lemma norm_at (i : Q) : ‖(G.normalize i).c i‖ = 1 := by
  change ‖G.c i / G.c i‖ = 1
  rw [div_self (G.cnz i), norm_one]

/-- Only strict rank below the selected radius is used. No splitting of tied
atoms, or exception for a large atom, is needed. -/
lemma select {e : Q → ℝ} (he : ∀ i, 0 ≤ e i) (hm : G.ν.E e ≤ 7.6/10^10)
    {T : Q → Prop} (ht : prob G.ν (fun i => ¬T i) < 0.00001) :
    ∃ i ∈ G.ν.set, T i ∧ e i ≤ 1/10^6 ∧ (G.normalize i).small ≤ 0.00078 := by
  let good := fun i => T i ∧ e i ≤ 1/10^6
  have hbad : prob G.ν (fun i => ¬ good i) ≤ 0.00078 := by
    have hi (i : Q) : bit (¬good i) ≤ bit (¬T i) + 10^6 * e i := by
      by_cases h : T i
      · rw [bit_not (not_not.mpr h)]
        by_cases h' : e i ≤ 1/10^6
        · rw [bit_not (not_not.mpr (show good i from ⟨h,h'⟩))]
          linarith only [he i]
        linarith only [h',bit_le (¬good i)]
      rw [bit_of h]
      linarith only [he i,bit_le (¬good i)]
    have h := G.ν.mono hi
    rw [G.ν.add,G.ν.mul] at h
    unfold prob at *
    linarith only [ht,hm,h]
  have hn : (G.ν.set.filter good).Nonempty := by
    by_contra h
    have hh : prob G.ν (fun i => ¬good i) = G.ν.total := by
      apply sum_congr rfl
      intro i hi
      dsimp only
      rw [bit_of (show ¬good i from fun hg => h ⟨i,mem_filter.mpr ⟨hi,hg⟩⟩)]
    linarith only [hbad,hh,G.unit]
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => ‖G.c i‖) hn
  refine ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2,?_⟩
  apply le_trans _ hbad
  change G.ν.E (fun j => bit (‖G.c j / G.c i‖ < 1)) ≤ _
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (bit_mono ?_) (G.ν.pos j)
  intro hlt hg
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (G.cnz i))] at hlt
  exact hlt.not_ge (hmin j (mem_filter.mpr ⟨hj,hg⟩))

/-- The four grids needed at a typical radius. Each comparison may use
its own choice of mesh, rotation and translation. -/
structure Ready (e : Q → ℝ) (i : Q) : Prop where
  z0 : band G.ν (G.p i) (G.normalize i).c ((G.normalize i).z i) (e i) 0.06
  w0 : band G.ν (G.p i) (G.normalize i).b ((G.normalize i).w i) (e i) 0.035
  z : ∀ j, band G.ν (G.p j) (G.normalize i).c ((G.normalize i).z j) (e j) 0.02
  w : ∀ j, band G.ν (G.p j) (G.normalize i).b ((G.normalize i).w j) (e j) 0.08

theorem group_energy {e : Q → ℝ} (he : ∀ i, 0 ≤ e i)
    {T : Q → Prop} (ht : prob G.ν (fun i => ¬T i) < 0.00001)
    (hr : ∀ i ∈ G.ν.set, T i → G.Ready e i) : 7.6/10^10 < G.ν.E e := by
  by_contra! hm
  obtain ⟨i,hi,hT,he0,hq⟩ := G.select he hm ht
  have h := hr i hi hT
  exact hm.not_gt ((G.normalize i).obstruction he (G.norm_at i) hq he0 h.z0 h.w0 h.z h.w)

end GroupData

/-- Average over any finite weighted family of places and groups. This
version allows the two vertex sets to vary across the family. -/
theorem energy {I : Type*} {Q X : I → Type*} (μ : Mass I) (hμ : μ.total = 1)
    (G : ∀ i, GroupData (Q i) (X i)) (e : ∀ i, Q i → ℝ) (T : ∀ i, Q i → Prop)
    (he : ∀ i j, 0 ≤ e i j)
    (ht : μ.E (fun i => prob (G i).ν (fun j => ¬T i j)) ≤ 2*tau)
    (hr : ∀ i ∈ μ.set, ∀ j ∈ (G i).ν.set, T i j → (G i).Ready (e i) j) :
    7.5/10^10 < μ.E (fun i => (G i).ν.E (e i)) := by
  let a := fun i => prob (G i).ν (fun j => ¬T i j)
  let b := fun i => (G i).ν.E (e i)
  have h : μ.total ≤ μ.E (fun i => 10^5*a i + (10^10/7.6)*b i) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (μ.pos i)
    change (1:ℝ) ≤ 10^5*a i + (10^10/7.6)*b i
    have ha : 0 ≤ a i := prob_nn _ _
    have hb : 0 ≤ b i := (G i).ν.nn (he i)
    rcases lt_or_ge (a i) 0.00001 with hs|hs
    · have hg : 7.6/10^10 < b i := (G i).group_energy (he i) (T := T i) hs (hr i hi)
      linarith only [hg,ha]
    linarith only [hs,hb]
  rw [hμ,μ.add,μ.mul,μ.mul] at h
  change μ.E a ≤ 2*tau at ht
  change 7.5/10^10 < μ.E b
  unfold tau at ht
  linarith only [ht,h]

end RichCircles.Quant.Disc
end
