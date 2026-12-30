module
public import PlaceWindow

/-! Convert the two experiments of the four-edge partition proof into
the arithmetic sampler. The partition is fixed before any place or cut. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open Walk Finset
open scoped Classical

variable {T : Type*} [Fintype T]
def toMass (p : Law T) : Mass T where
  set := univ
  w i := p.E fun j => bit (j=i)
  pos _ := p.nonneg (fun _ => bit_nn _)

lemma toMass_E (p : Law T) (f : T → ℝ) : (toMass p).E f = p.E f := by
  change (∑ i, p.E (fun j => bit (j=i)) * f i) = _
  simp only [← Law.right]
  rw [← p.sum univ (fun i j => bit (j=i) * f i)]
  apply p.congr
  intro j
  simp [bit]

lemma toMass_unit (p : Law T) : (toMass p).total = 1 :=
  (toMass_E p _).trans (p.const 1)

def equalChoice (p : Law T) : Law (T ⊕ T) where
  E f := (1/2)*(p.E (fun x => f (.inl x)) + p.E (fun x => f (.inr x)))
  const c := by rw [p.const]; ring
  add f g := by rw [p.add,p.add]; ring
  scale c f := by rw [p.scale,p.scale]; ring
  mono h := mul_le_mul_of_nonneg_left (add_le_add (p.mono fun x => h (.inl x))
    (p.mono fun x => h (.inr x))) (by norm_num)

variable {P Q K : Type*} [Fintype P] [Fintype Q] [Field K]
variable {G : Graph P Q}

structure Layout (G : Graph P Q) (K : Type*) [Field K] where
  z : P → K
  u : Q → K
  w : P → K
  b : Q → K
  injP : Function.Injective z
  injQ : Function.Injective u
  nz : ∀ x q, G.edge x q → z x-u q ≠ 0
  reciprocal : ∀ x q, G.edge x q → w x-b q = (z x-u q)⁻¹

namespace Layout
variable (l : Layout G K) (π : Partition Q)

/-- Values on nonedges are immaterial. Extending by one avoids taking
an order at zero and does not change any integral on the edge law. -/
def diff (e : P × Q) := if G.edge e.1 e.2 then l.z e.1-l.u e.2 else 1
lemma diffNZ (e : P × Q) : l.diff e ≠ 0 := by
  unfold diff; split
  · exact l.nz _ _ ‹_›
  · exact one_ne_zero

lemma pointsCongr (q : Q) {f g : P → ℝ} (h : ∀ x, G.edge x q → f x = g x) :
    (G.points q).E f = (G.points q).E g := by
  change (∑ x, G.toP q x * f x) = ∑ x, G.toP q x * g x
  apply sum_congr rfl
  intro x _
  by_cases hx : G.edge x q
  · rw [h x hx]
  · simp [Graph.toP,Graph.a,hx]

lemma groupCongr {x : P} {q : Q} (he : G.edge x q) {f g : Q → ℝ}
    (h : ∀ r, G.edge x r → π.tag r = π.tag q → f r = g r) :
    (G.group π (x,q)).E f = (G.group π (x,q)).E g := by
  rw [G.groupEval π x q he,G.groupEval π x q he,Partition.mean,Partition.mean]
  congr 1
  change (∑ r, G.toQ x r * (π.ind (π.tag q) r * f r)) =
    ∑ r, G.toQ x r * (π.ind (π.tag q) r * g r)
  apply sum_congr rfl
  intro r _
  by_cases hr : G.edge x r
  · by_cases ht : π.tag r = π.tag q
    · rw [h r hr ht]
    · simp [Partition.ind,ht]
  · simp [Graph.toQ,Graph.a,hr]

variable [Nonempty P]
lemma incCongr {f g : P × Q → ℝ} (h : ∀ x q, G.edge x q → f (x,q) = g (x,q)) :
    G.inc.E f = G.inc.E g := by
  rw [G.byCenter,G.byCenter]
  exact G.κ.congr fun q => pointsCongr q fun x he => h x q he

lemma groupAverage (G : Graph P Q) (f : P × Q → ℝ) :
    G.inc.E (fun e => (G.group π e).E (fun r => f (e.1,r))) = G.inc.E f := by
  let p : Law (P × Q) := {
    E := fun g => G.inc.E (fun e => (G.group π e).E (fun r => g (e.1,r)))
    const := fun c => by simp only [Law.const]
    add := fun _ _ => by simp only [Law.add]
    scale := fun _ _ => by simp only [Law.scale]
    mono := fun h => G.inc.mono fun e => (G.group π e).mono fun r => h (e.1,r) }
  change p.E f = G.inc.E f
  rw [← toMass_E p,← toMass_E G.inc]
  apply sum_congr rfl
  intro i _
  have h := G.groupMarginal π (fun x q => bit ((x,q) = i)) (by
    intro x q; rw [abs_of_nonneg (bit_nn _)]; exact bit_le _)
  exact congrArg (· * f i) h

def sampler : Sampler K ((P × Q) ⊕ (P × Q)) (P × Q) where
  d := l.diff
  nz := l.diffNZ
  centers := toMass (equalChoice G.inc)
  one := toMass_unit _
  star := Sum.elim (fun e => (toMass (G.points e.2)).push (fun x => (x,e.2)))
    (fun e => (toMass (G.group π e)).push (fun r => (e.1,r)))
  normalized := by
    rintro (e|e) <;> simp only [Sum.elim_inl,Sum.elim_inr,Mass.push_total,toMass_unit]

theorem uniformEdge (f : P × Q → ℝ) : (l.sampler π).edges.E f = G.inc.E f := by
  simp only [Sampler.edges,sampler,Mass.mix_E,toMass_E,equalChoice,Sum.elim_inl,
    Sum.elim_inr,Mass.push_E]
  rw [groupAverage π G f]
  have h : G.inc.E (fun e => (G.points e.2).E (fun x => f (x,e.2))) = G.inc.E f := by
    rw [G.byCenter,G.byCenter f]
    simp only [Law.const]
  rw [h]; ring

def experiment (G : Graph P Q) (π : Partition Q) (f : (P × Q) × (P × Q) → ℝ) :=
  (1/2)*(G.inc.E (fun e => (G.points e.2).E (fun y => f (e,(y,e.2)))) +
         G.inc.E (fun e => (G.group π e).E (fun r => f (e,(e.1,r)))))

theorem joint (f : (P × Q) × (P × Q) → ℝ) :
    (l.sampler π).joint.E f = experiment G π f := by
  simp only [Sampler.joint,sampler,Mass.mix_E,Mass.pair_E,toMass_E,equalChoice,
    Sum.elim_inl,Sum.elim_inr,Mass.push_E,experiment]
  congr 2
  · rw [G.byCenter,G.byCenter]
    simp only [Law.const]
  · conv_rhs => rw [← groupAverage π G]
    apply incCongr
    intro x q he
    apply groupCongr π he
    intro r _ ht
    simp only [Graph.group,ht]

end Layout
end RichCircles.Cuts.Arithmetic
end
