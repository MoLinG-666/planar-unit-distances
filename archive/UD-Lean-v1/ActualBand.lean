module
public import ActualSample

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open NumberField Mesh
open Real (exp log)
namespace Layout
variable [Field K] [NumberField K] {l : Layout G K} {v : InfinitePlace K}
variable {m M : ℝ} {r c : PartitionBits (P ⊕ Q)}
abbrev Inc (G : Graph P Q) := {e : P × Q // G.edge e.1 e.2}

def incMass (G : Graph P Q) : Mass (Inc G) := (toMass G.inc).keep (fun e => G.edge e.1 e.2)
lemma incE (G : Graph P Q) (f : Inc G → ℝ) (g : P × Q → ℝ)
    (h : ∀ e : Inc G, f e = g e.val) : (incMass G).E f = G.inc.E g := by
  rw [incMass,keep_E,toMass_E]
  apply incCongr
  intro x q hx
  rw [extendByZero,dite_eq_left hx]
  exact h _
lemma incUnit (G : Graph P Q) : (incMass G).total = 1 :=
  (incE G (fun _ => 1) (fun _ => 1) (fun _ => rfl)).trans (G.inc.const 1)

namespace ChartsAt
variable {x : P} {q : Q} (π : Partition Q) (d : l.ChartsAt v m M r c)
def dev (l : Layout G K) (v : InfinitePlace K) (m : ℝ) (e : P × Q) :=
  |-log (v (l.z e.1-l.u e.2))-m|

omit [Nonempty P] in
lemma annulus (l : Layout G K) {x : P} {q : Q} (h : G.edge x q)
    (hd : dev l v m (x,q) ≤ 8*M) :
    (1 ≤ distAt (l.Z' v) (m+8*M) (.inr q) (.inl x) ∧
      distAt (l.Z' v) (m+8*M) (.inr q) (.inl x) ≤ diameterCap M) ∧
    distAt (l.U' v) (-(m+8*M)) (.inr q) (.inl x) ≤ 1 := by
  have hv : 0 < v (l.z x-l.u q) := v.val.pos (l.nz _ _ h)
  change |-log (v (l.z x-l.u q))-m| ≤ 8*M at hd
  have e : distAt (l.Z' v) (m+8*M) (.inl x) (.inr q) =
      exp (m+8*M+log (v (l.z x-l.u q))) := by
    rw [distAt,l.normZ,Real.exp_add (m+8*M),Real.exp_log hv]
  rw [Mesh.symm,Mesh.symm (l.U' v)]
  have ha : 1 ≤ distAt (l.Z' v) (m+8*M) (.inl x) (.inr q) := by
    rw [e,Real.one_le_exp_iff];linarith only [(abs_le.mp hd).2]
  refine ⟨⟨ha,?_⟩,?_⟩
  · rw [e]
    exact (Real.exp_le_exp.mpr (show m+8*M+log (v (l.z x-l.u q)) ≤ 16*M by
      linarith only [(abs_le.mp hd).1])).trans (le_add_of_nonneg_right (by norm_num))
  · exact (le_mul_of_one_le_left (Mesh.pos _ _ _ _) ha).trans_eq (l.prodD _ _ h)

lemma regionMem {V : Type} [Fintype V] (a : PartitionBits V) (F : V → Prop) (y : V) (h : F y) :
    Mesh.key (a y) ∈ region a F := mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def band (e : Inc G) : Band (Mesh.count (diameterCap M)) M where
  toSample := sample π d e.property
  deviation i := dev l v m (e.val.1,centerOf e.property i)
  pos _ := abs_nonneg _
  annulusZ i hi := by
    apply regionMem
    exact (annulus l (ce e.property i) hi).1
  annulusW i hi := by
    apply regionMem
    exact (annulus l (ce e.property i) hi).2

theorem mean : (incMass G).E (fun e => (band π d e).mean) = G.inc.E (dev l v m) := by
  rw [← groupAverage π G (dev l v m)]
  apply incE
  rintro ⟨⟨x,q⟩,hx⟩
  change (toMass (G.group π (x,q))).E (fun i => dev l v m (x,centerOf hx i)) = _
  rw [toMass_E]
  apply groupCongr π hx
  intro i hi _
  rw [centerOf,ite_eq_left hi]

theorem meanCost :
    (incMass G).E (fun e => (band π d e).cost) = gap G π r + gap G π c := by
  let F := fun e : P × Q => lossAt G π r e e.2 + lossAt G π c e e.2
  have e : gap G π r + gap G π c = G.inc.E F := (G.inc.add _ _).symm
  rw [e,← groupAverage π G F]
  apply incE
  rintro ⟨⟨x,q⟩,hx⟩
  refine (cost π d hx).trans ?_
  apply groupCongr π hx
  intro i _ hi
  simp only [F,lossAt,Graph.group,hi]
end ChartsAt
end Layout

end RichCircles.Cuts.Arithmetic
end
