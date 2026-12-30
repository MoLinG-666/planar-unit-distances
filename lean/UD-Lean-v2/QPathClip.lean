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
def sw (x q y : P ⊕ Q) (t : ℝ) :=
  choose t (fun s => (patterns v m.layout.Z s).E (testScore x q y))
    (fun s => (patterns v m.layout.U (-s)).E (testScore x q y))

lemma sw_major (x q y : P ⊕ Q) (s : ℝ) :
    sw m v x q y (median m π v) s = (major m π v s).E (testScore x q y) := by
  unfold sw choose major
  split <;> rfl

omit [Nonempty P] in
lemma sw_int {x q y : P ⊕ Q} {j : Jump} (D : Dist v m.layout.Z m.layout.U x q y j)
    (t : ℝ) : Integrable (sw m v x q y t) := by
  cases v with
  | inl w =>
    simp only [sw,embeddedScore]
    exact (D.embedded.switched 100 t).1
  | inr w =>
    simp only [sw,patterns,pure_E]
    exact (exactCharts.single j t).1.congr (D.allCuts.mono fun _ h => (h t).symm)

def combined (x q y : P ⊕ Q) : Test P Q :=
  fun t _ => testScore x q y t.1 + testScore x q y t.2

lemma split_integral {x q y : P ⊕ Q} {j : Jump} (D : Dist v m.layout.Z m.layout.U x q y j) :
    (∫ s, sw m v x q y (L m π v) s + sw m v x q y (R m π v) s) =
      (∫ s in fullWindow m.layout π v, avg m.layout π v (combined x q y) s) +
      2*(∫ s in (fullWindow m.layout π v)ᶜ, (major m π v s).E (testScore x q y)) := by
  have h := lr m π v
  erw [←integral_add_compl (measWindow m.layout π v)
    ((sw_int m v D (L m π v)).add (sw_int m v D (R m π v))), ← integral_const_mul]
  simp only [Pi.add_apply]
  rw [window]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (avoid (R m π v))] with s hs hn
    simp only [sw,choose,hs.1.not_gt,hs.2.lt_of_ne hn,ite_false,ite_true]
    simp only [avg,combined,gridsAt,parE,Mass.add,Mass.const,patterns_one,mul_one]
    exact add_comm _ _
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with s hs
    rw [←sw_major,two_mul]
    have k : ¬(L m π v ≤ s ∧ s ≤ R m π v) := hs
    rcases lt_or_ge s (L m π v) with a|a
    · simp only [sw,choose,a,a.trans_le h.1,a.trans_le (ordered m π v),ite_true]
    have b : R m π v < s := lt_of_not_ge (fun hh => k ⟨a,hh⟩)
    simp only [sw,choose,a.not_gt,b.le.not_gt,(h.2.trans b.le).not_gt,ite_false]

lemma pay (u w a b : ℝ) :
    Real.sqrt 2*Real.exp (-100) +
        6*bit (¬(u-100+100 ≤ a ∧ u-100+100 ≤ b ∧ a+100 ≤ w+100 ∧ b+100 ≤ w+100)) ≤
    (Real.sqrt 2/2*Real.exp (-100) + 6*(bit (a<u)+bit (w<a))) +
    (Real.sqrt 2/2*Real.exp (-100) + 6*(bit (b<u)+bit (w<b))) := by
  simp only [sub_add_cancel,add_le_add_iff_right]
  by_cases h : u ≤ a ∧ u ≤ b ∧ a ≤ w ∧ b ≤ w
  · rw [bit_not (not_not.mpr h)]
    linarith only [bit_nn (a < u),bit_nn (w < a),bit_nn (b < u),bit_nn (w < b)]
  rw [bit_of h]
  push Not at h
  by_cases h₁ : a < u
  · rw [bit_of h₁]; linarith only [bit_nn (w < a),bit_nn (b < u),bit_nn (w < b)]
  by_cases h₂ : b < u
  · rw [bit_of h₂]; linarith only [bit_nn (a < u),bit_nn (w < a),bit_nn (w < b)]
  by_cases h₃ : w < a
  · rw [bit_of h₃]; linarith only [bit_nn (a < u),bit_nn (b < u),bit_nn (w < b)]
  rw [bit_of (h (le_of_not_gt h₁) (le_of_not_gt h₂) (le_of_not_gt h₃))]
  linarith only [bit_nn (a < u),bit_nn (b < u),bit_nn (w < a)]

lemma clip_local {x q y : P ⊕ Q} {e f : P × Q}
    (h : (m.layout.sampler π).distinct (e,f))
    (D : Dist v m.layout.Z m.layout.U x q y ((m.layout.sampler π).jump v ⟨(e,f),h⟩)) :
    (∫ s in fullWindow m.layout π v, avg m.layout π v (combined x q y) s) +
      2*(∫ s in (fullWindow m.layout π v)ᶜ, (major m π v s).E (testScore x q y)) +
      defectAt m π v e f ≤ 2*((m.layout.sampler π).jump v ⟨(e,f),h⟩).base +
      costAt m π v e + costAt m π v f := by
  rw [←split_integral m π v D,defectAt,dite_eq_left h]
  let B := m.layout.sampler π
  let i : B.Path := ⟨(e,f),h⟩
  cases v with
  | inl w =>
    simp only [sw,embeddedScore]
    refine (Moment.clipped_path D.embedded rfl _ _).trans ?_
    rw [add_assoc,add_assoc]
    exact add_le_add_right (pay (core m π (.inl w)).L (core m π (.inl w)).R
      (B.order (.inl w) e) (B.order (.inl w) f)) _
  | inr w =>
    have eq : (fun s => sw m (.inr w) x q y (L m π (.inr w)) s +
        sw m (.inr w) x q y (R m π (.inr w)) s) =ᵐ[volume]
        fun s => choose (L m π (.inr w)) (exactCharts.R (B.jump (.inr w) i))
          (exactCharts.W (B.jump (.inr w) i)) s +
        choose (R m π (.inr w)) (exactCharts.R (B.jump (.inr w) i))
          (exactCharts.W (B.jump (.inr w) i)) s :=
      by
        simp only [sw,patterns,pure_E]
        exact D.allCuts.mono fun _ h' => congrArg₂ (·+·) (h' _) (h' _)
    rw [integral_congr_ae eq,Clipping.integral_identity]
    simp only [costAt,arch,add_zero]
    exact Clipping.finite _ rfl _ _


lemma clip {x q y : P ⊕ Q} {e f : P × Q}
    (h : (m.layout.sampler π).distinct (e,f))
    (D : ∀ u, Dist u m.layout.Z m.layout.U x q y ((m.layout.sampler π).jump u ⟨(e,f),h⟩)) :
    central m π x q y + 2*tails m π x q y + defect m π e f ≤ cost m π e + cost m π f := by
  have hi := (weights m.primes).mono fun u => clip_local m π u h (D u)
  have hz : (weights m.primes).E (fun u => ((m.layout.sampler π).jump u ⟨(e,f),h⟩).base) = 0 :=
    (m.layout.sampler π).formula _
  simp only [Mass.add,Mass.mul,hz,mul_zero,zero_add] at hi
  exact hi

lemma clipP {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) (ne : x ≠ y) :
    central m π (.inl x) (.inr q) (.inl y) + 2*tails m π (.inl x) (.inr q) (.inl y)
      + defect m π (x,q) (y,q) ≤ cost m π (x,q) + cost m π (y,q) := by
  have hn := (not_congr (m.layout.sameP hx hy)).mpr ne
  exact clip m π hn (fun u => Finish.SiteData.atQ m u hx hy hn)

lemma clipQ {x : P} {q r : Q} (hx : G.edge x q) (hy : G.edge x r) (ne : q ≠ r) :
    central m π (.inr q) (.inl x) (.inr r) + 2*tails m π (.inr q) (.inl x) (.inr r)
      ≤ cost m π (x,q) + cost m π (x,r) := by
  have hn := (not_congr (m.layout.sameQ hx hy)).mpr ne
  exact (le_add_of_nonneg_right (defect_nonneg m π (x,q) (x,r))).trans
    (clip m π hn (fun u => Finish.SiteData.atP m u hx hy hn))

lemma int_major {x q y : P ⊕ Q} {j : Jump} (D : Dist v m.layout.Z m.layout.U x q y j) :
    Integrable (fun s => (major m π v s).E (testScore x q y)) := by
  simp_rw [←sw_major]
  exact sw_int m v D _

omit [Nonempty P] in
lemma rerror (a : ℝ) :
    Integrable (fun s => rr m v a s - bit (s<a)) ∧
      (∫ s, |rr m v a s - bit (s<a)|) ≤ arch 1.1 v := by
  cases v with
  | inr w => simp [rr,arch]
  | inl w =>
    exact ⟨(Squares.rowLaw a).integrable,(Squares.rowLaw a).absolute.le.trans Moment.absolute.le⟩

omit [Nonempty P] in
lemma cerror (a : ℝ) :
    Integrable (fun s => cc m v a s - (1-bit (s<a))) ∧
      (∫ s, |cc m v a s - (1-bit (s<a))|) ≤ arch 1.1 v := by
  cases v with
  | inr w => simp [cc,arch]
  | inl w =>
    exact ⟨(Squares.colLaw a).integrable,(Squares.colLaw a).absolute.le.trans Moment.absolute.le⟩

lemma repeat_int {x : P} {q : Q} (hx : G.edge x q) :
    Integrable (fun s => (major m π v s).E (fun i => 1 - bit (hit i (x,q)))) := by
  let a := (m.layout.sampler π).order v (x,q)
  let t := median m π v
  have hi := ((stepIntegral t a).1.sub (rerror m v a).1).indicator (measurableSet_Iio (a := t))
  have hj := ((stepIntegral a t).1.sub (cerror m v a).1).indicator (measurableSet_Iio (a := t)).compl
  apply (hi.add hj).congr
  filter_upwards [inc_pair m π v hx] with s hs
  rw [Mass.sub,Mass.const,major_total,mul_one]
  rcases lt_or_ge s t with h|h
  · have hm : s ∈ Set.Iio t := h
    rw [Pi.add_apply,Set.indicator_of_mem hm, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm),
      major,ite_eq_left h,hs.1]
    simp only [Pi.sub_apply,delta,bit_of h]
    ring
  · have hm : s ∉ Set.Iio t := h.not_gt
    rw [Pi.add_apply,Set.indicator_of_notMem hm, Set.indicator_of_mem (Set.mem_compl hm),
      major,ite_eq_right h.not_gt,hs.2]
    simp only [Pi.sub_apply,delta,bit_not h.not_gt]
    ring

omit [Fintype P] [Fintype Q] [Nonempty P] in
lemma repeat_score (x q : P ⊕ Q) (t : PartitionBits (P ⊕ Q)) :
    testScore x q x t = 1-bit (t x=t q) := by
  change bit (t x=t x) - (1/2)*(bit (t x=t q)+bit (t q=t x)) = _
  rw [bit_of rfl,eq_comm (a := t q)]
  ring

lemma tails_intP {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) :
    IntegrableOn (fun s => (major m π v s).E (testScore (.inl x) (.inr q) (.inl y)))
      (fullWindow m.layout π v)ᶜ := by
  by_cases h : x = y
  · subst y
    rw [funext (repeat_score (Sum.inl x) (Sum.inr q))]
    exact (repeat_int m π v hx).integrableOn
  have hn := (not_congr (m.layout.sameP hx hy)).mpr h
  exact (int_major m π v (Finish.SiteData.atQ m v hx hy hn)).integrableOn

lemma tails_intQ {x : P} {q r : Q} (hx : G.edge x q) (hy : G.edge x r) :
    IntegrableOn (fun s => (major m π v s).E (testScore (.inr q) (.inl x) (.inr r)))
      (fullWindow m.layout π v)ᶜ := by
  by_cases h : q = r
  · subst r
    rw [funext (repeat_score (Sum.inr q) (Sum.inl x))]
    have hq : (fun t : PartitionBits (P ⊕ Q) => 1-bit (t (.inr q)=t (.inl x))) =
        (fun t => 1-bit (hit t (x,q))) := by
      funext t; rw [eq_comm (a := t (.inr q))]; rfl
    rw [hq]
    exact (repeat_int m π v hx).integrableOn
  have hn := (not_congr (m.layout.sameQ hx hy)).mpr h
  exact (int_major m π v (Finish.SiteData.atP m v hx hy hn)).integrableOn

end RichCircles.Quant.Paths
end
