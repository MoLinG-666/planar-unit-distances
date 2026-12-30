module
public import EndLabels

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}
namespace SiteData
open ExpansionData
variable (M : Reduction.Model G) (a : Scale p) (v : Index M.K)

abbrev sam := M.layout.sampler (Partition.start Q)
def med := ((sam M).core a v).m
def ord (e : P × Q) := (sam M).order v e
def dev (e : P × Q) (s : ℝ) := |delta (ord M v e) (med M a v) s|
def law (s : ℝ) := if s < med M a v then patterns v M.layout.Z s else patterns v M.layout.U (-s)
def E (g : Labels P Q → ℝ) (s : ℝ) := (law M a v s).E g
def err (e : P × Q) (s : ℝ) := (law M a v s).E fun i => |gapB e i - dev M a v e s|
def cost (e : P × Q) := (rules a v).err (ord M v e)
lemma unit (s : ℝ) : (law M a v s).total = 1 := by unfold law;split <;> exact patterns_one _ _ _
lemma meas (g : Labels P Q → ℝ) : Measurable (E M a v g) := by
  have h := (patterns_meas v M.layout.U g).comp (measurable_id'.neg)
  have eq : E M a v g = fun s => if s < med M a v then (patterns v M.layout.Z s).E g else (patterns v M.layout.U (-s)).E g := by
    ext s;unfold E law;split <;> rfl
  rw [eq];exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (patterns_meas _ _ _) h

lemma eqF (s : ℝ) : G.inc.E (fun e => dev M a v e s) = M.f v s := by
  have h := ((sam M).core a v).disagreement ((sam M).ord_one v) s
  have e := Mass.push_E (sam M).edges ((sam M).order v) (fun x => ‖delta x (med M a v) s‖)
  rw [sam, Layout.uniformEdge] at e
  simp only [Real.norm_eq_abs] at e
  exact e.symm.trans (h.symm.trans (M.layout.edgeMinority (Partition.start Q) v s))

lemma absBit {T : Type} (m : Mass T) (h : m.total = 1) (f : T → Prop) (d : ℝ)
    (k : d = 0 ∨ d = 1) :
    m.E (fun i => |bit (¬ f i) - d|) = |m.E (fun i => bit (f i)) - (1-d)| := by
  have z : 0 ≤ m.E (fun i => bit (f i)) := m.nn fun _ => bit_nn _
  have y : m.E (fun i => bit (f i)) ≤ 1 := (m.mono (g := fun _ => 1)
    (fun _ => bit_le _)).trans_eq (by rw [Mass.const,h,mul_one])
  rcases k with rfl|rfl
  · simp only [sub_zero,abs_of_nonneg (bit_nn _)]
    simp only [Edge.neg,Mass.sub,Mass.const,h,mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr y)];ring
  · simp only [Edge.neg,sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,abs_neg,abs_of_nonneg (bit_nn _),
      sub_zero,abs_of_nonneg z]

lemma proofErr {x : P} {q : Q} (he : G.edge x q) :
    ∀ᵐ s ∂volume, err M a v (x,q) s ≤ cost M a v (x,q) s := by
  let t := ord M v (x,q)
  have nz := M.layout.nz x q he
  have zz : (md v).ab (M.layout.Z (.inl x)-M.layout.Z (.inr q)) = Real.exp (-t) := by
    simp only [t,ord,sam,Sampler.order,Layout.sampler,Layout.diff,he,ite_true,neg_neg,
      Real.exp_log ((md v).ab.pos nz)]; rfl
  have ww : (md v).ab (M.layout.U (.inl x)-M.layout.U (.inr q)) = Real.exp t := by
    change (md v).ab (M.layout.w x-M.layout.b q) = _
    simp only [t,ord,sam,Sampler.order,Layout.sampler,Layout.diff,he,ite_true,
      Real.exp_neg,Real.exp_log ((md v).ab.pos nz),M.layout.reciprocal _ _ he,map_inv₀]
  filter_upwards [avoid t] with s hs
  let d := dev M a v (x,q) s
  have binary : d = 0 ∨ d = 1 := by
    unfold d dev delta bit
    split_ifs <;> norm_num
  erw [err,show _ = _ from absBit (law M a v s) (unit M a v s)
    (fun i => i (.inl x)=i (.inr q)) d binary]
  have row (h : s < med M a v) : 1-d = bit (s<t) := by
    unfold d dev delta
    rw [bit_of h]
    change 1-|bit (s<t)-1| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (bit_le _))];ring
  have col (h : ¬ s < med M a v) : 1-d = 1-bit (s<t) := by
    unfold d dev delta
    rw [bit_not h,sub_zero,abs_of_nonneg (bit_nn _)]
  cases v with
  | inr v =>
    have eq : (law M a (.inr v) s).E (fun i => bit (i (.inl x)=i (.inr q))) = 1-d := by
      unfold law
      split
      next h => rw [patterns,pure_E,rtest zz,row h,le_iff_lt_or_eq,or_iff_left hs]
      next h => rw [patterns,pure_E,ctest ww,col h,←Edge.neg,not_lt]
    rw [eq,sub_self,abs_zero];exact le_rfl
  | inl v =>
    have z : ‖v.embedding (M.layout.Z (.inl x))-v.embedding (M.layout.Z (.inr q))‖ = Real.exp (-t) := by
      rw [← map_sub,NumberField.InfinitePlace.norm_embedding_eq];exact zz
    have w : ‖v.embedding (M.layout.U (.inl x))-v.embedding (M.layout.U (.inr q))‖ = Real.exp t := by
      rw [← map_sub,NumberField.InfinitePlace.norm_embedding_eq];exact ww
    have u := Squares.errorBounds t s
    unfold law
    split
    next h =>
      rw [Edge.agreeOrd,Squares.rowEq (v.embedding ∘ M.layout.Z) (x:=.inl x) (y:=.inr q) z,row h]
      change |Squares.rowError t s| ≤ Squares.failure t s
      unfold Squares.failure
      nlinarith only [u.1,abs_nonneg (Squares.colError t s)]
    next h =>
      rw [Edge.agreeOrd,Squares.colEq (v.embedding ∘ M.layout.U) (x:=.inl x) (y:=.inr q) w,col h]
      change |Squares.colError t s| ≤ Squares.failure t s
      unfold Squares.failure
      nlinarith only [u.2,abs_nonneg (Squares.rowError t s)]
end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
