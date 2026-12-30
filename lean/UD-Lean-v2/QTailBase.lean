module
public import QWindow
public import EndOverlap
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tail
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc QWin Finset
open Paths ActualGrid
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
set_option linter.unusedSectionVars false

abbrev Lab (P Q : Type) := PartitionBits (P ⊕ Q)
structure High (G : Graph P Q) : Prop where
  max : ∃ a c, Pick.Maximal G.edge a c gamma
  deg : 10^90 ≤ G.dQ

def miss (G : Graph P Q) (x : P ⊕ Q) (i : Lab P Q) := Finish.I (dom G i) (i x)
def both (G : Graph P Q) (e : P × Q) (i : Lab P Q) :=
  Finish.co (dom G i) (i (.inl e.1)) (i (.inr e.2))
def dis (e : P × Q) (i : Lab P Q) := Finish.b (i (.inl e.1)) (i (.inr e.2))
def ell (G : Graph P Q) (i : Lab P Q) :=
  Edge.mass G (fun x => i (.inl x) ≠ dom G i) (fun q => i (.inr q) ≠ dom G i)
def J (G : Graph P Q) (i : Lab P Q) := G.inc.E fun e => both G e i
def ord (e : P × Q) := (m.layout.sampler π).order v e
def dev (e : P × Q) (s : ℝ) := |delta (ord m π v e) (median m π v) s|
def dif (s : ℝ) (i : Lab P Q) := G.inc.E (fun e => |dis e i - dev m π v e s|)
def noise := avg m.layout π v (I G)

lemma f0 (s : ℝ) : 0 ≤ m.f v s := Finish.SiteData.F0 m v s

lemma noise0 (s : ℝ) : 0 ≤ noise m π v s :=
  Mass.nn _ fun _ => G.inc.nonneg fun _ => bit_nn _

lemma eqF (s : ℝ) : G.inc.E (fun e => dev m π v e s) = m.f v s := by
  have h := (core m π v).disagreement ((m.layout.sampler π).ord_one v) s
  have e := Mass.push_E (m.layout.sampler π).edges ((m.layout.sampler π).order v)
    (fun x => ‖delta x (median m π v) s‖)
  rw [Layout.uniformEdge] at e
  simp only [Real.norm_eq_abs] at e
  exact e.symm.trans (h.symm.trans (m.layout.edgeMinority π v s))

lemma meas (g : Lab P Q → ℝ) : Measurable (fun s => (major m π v s).E g) := by
  have h := (patterns_meas v m.layout.U g).comp (measurable_id'.neg)
  have eq : (fun s => (major m π v s).E g) = fun s => if s < median m π v
      then (patterns v m.layout.Z s).E g else (patterns v m.layout.U (-s)).E g := by
    ext s; unfold major; split <;> rfl
  rw [eq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (patterns_meas _ _ _) h

def badAt (e : P × Q) := avg m.layout π v
  (fun t b => bit (bad t.1 t.2 (event b) e))

private lemma elementary (A B C D : Prop) :
    |bit (¬(if A then C else D)) - abs (bit B - bit A)| ≤ bit (¬((C ↔ B) ∧ (D ↔ ¬B))) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    norm_num [bit,a,b,c,d]

lemma dif_le (s : ℝ) (e : P × Q) :
    (major m π v s).E (fun i => |dis e i - dev m π v e s|) ≤ badAt m π v e s := by
  let F := fun t : Joint (P ⊕ Q) => if s < median m π v then t.1 else t.2
  have h (g : Lab P Q → ℝ) :
      (major m π v s).E g = (gridsAt v m.layout.Z m.layout.U s).E (fun t => g (F t)) := by
    by_cases hs : s < median m π v <;>
      simp only [major,gridsAt,F,hs,ite_true,ite_false,parE,Mass.const,patterns_one,mul_one]
  rw [h,badAt,avg,bit_event]
  apply Mass.mono
  intro t
  change |bit (¬ hit (F t) e) - abs (bit (s < ord m π v e) - bit (s < median m π v))| ≤
    bit (¬ ((hit t.1 e ↔ s < ord m π v e) ∧ (hit t.2 e ↔ ¬ s < ord m π v e)))
  have hh : hit (F t) e = if s < median m π v then hit t.1 e else hit t.2 e := by
    unfold F; split <;> rfl
  rw [hh]
  exact elementary _ _ _ _

lemma dif_avg (s : ℝ) : (major m π v s).E (dif m π v s) ≤ noise m π v s := by
  unfold dif noise avg I Edge.failure
  rw [swapLaw,swapLaw]
  exact G.inc.mono (dif_le m π v s)

lemma ell_nn (i : Lab P Q) : 0 ≤ ell G i := G.inc.nonneg fun _ => add_nonneg (bit_nn _) (bit_nn _)

lemma dis_le (s : ℝ) (i : Lab P Q) :
    G.inc.E (fun e => dis e i) ≤ m.f v s + dif m π v s i := by
  rw [←eqF m π,dif,←Law.add]
  exact G.inc.mono fun _ => sub_le_iff_le_add'.mp (le_abs_self _)

lemma ell_le (h : High G) (s : ℝ) (i : Lab P Q) : ell G i ≤ 8*(m.f v s + dif m π v s i) := by
  obtain ⟨a,c,mx⟩ := h.max
  exact (agree mx h.deg i).trans (mul_le_mul_of_nonneg_left (dis_le m π v s i) (by norm_num))

lemma ell_avg (h : High G) (s : ℝ) : (major m π v s).E (ell G) ≤ 8*(m.f v s + noise m π v s) := by
  have t := (major m π v s).mono (ell_le m π v h s)
  rw [Mass.mul,Mass.add,Mass.const,major_total,mul_one] at t
  linarith only [t,dif_avg m π v s]

lemma joint_one (h : High G) {θ s : ℝ} (ht : sigma ≤ θ) (hu : θ ≤ tau) (hf : m.f v s ≤ θ)
    (i : Lab P Q) : J G i ≤ 1.3*θ^gamma*(m.f v s+dif m π v s i)+16*dif m π v s i := by
  obtain ⟨a,c,mx⟩ := h.max
  refine joint_miss ht hu (f0 _ _ _) hf (G.inc.nonneg fun _ => abs_nonneg _)
    (one_div_le_one_div_of_le (by norm_num) h.deg) (ell_nn i) (ell_le m π v h s i)
    (rect_le G (fun x => i (.inl x) ≠ dom G i) (fun q => i (.inr q) ≠ dom G i))
    (Labels.joint mx h.deg (fun x => i (.inl x) ≠ dom G i) (fun q => i (.inr q) ≠ dom G i)) ?_
  refine le_trans ?_ (add_le_add_left (dis_le m π v s i) _)
  unfold ell Edge.mass dis J both
  rw [←Law.scale,←Law.add]
  exact G.inc.mono fun _ => (Finish.basic _ _ _).2

lemma joint_avg (h : High G) {θ s : ℝ} (ht : sigma ≤ θ) (hu : θ ≤ tau) (hf : m.f v s ≤ θ) :
    (major m π v s).E (J G) ≤ 1.3*θ^gamma*(m.f v s+noise m π v s)+16*noise m π v s := by
  have t := (major m π v s).mono (joint_one m π v h ht hu hf)
  simp only [Mass.add,Mass.mul,Mass.const,major_total,mul_one] at t
  have ht' := sigma_pos.trans_le ht
  have k := dif_avg m π v s
  exact t.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right k _) (by positivity))
    (mul_le_mul_of_nonneg_left k (by norm_num)))

end RichCircles.Quant.Tail
end
