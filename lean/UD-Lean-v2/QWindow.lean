module
public import QPathDefs

/-! No dependence of the quantiles on the eventual partition. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.QWin
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc Paths Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)

def dom (G : Graph P Q) (i : PartitionBits (P ⊕ Q)) : P ⊕ Q → Bool :=
  (exists_max_image univ (fun l => Edge.mass G (fun x => i (.inl x) = l)
    (fun q => i (.inr q) = l)) univ_nonempty).choose

lemma agree {a c : ℝ} (mx : Pick.Maximal G.edge a c gamma) (hd : 10^90 ≤ G.dQ)
    (i : PartitionBits (P ⊕ Q)) :
    G.inc.E (fun e => bit (i (.inl e.1) ≠ dom G i) + bit (i (.inr e.2) ≠ dom G i)) ≤
    8 * G.inc.E (fun e => bit (i (.inl e.1) ≠ i (.inr e.2))) := by
  apply Labels.agreement_mode mx hd (fun x => i (.inl x)) (fun q => i (.inr q)) (dom G i)
  intro j _
  exact (exists_max_image univ (fun l => Edge.mass G (fun x => i (.inl x) = l)
    (fun q => i (.inr q) = l)) univ_nonempty).choose_spec.2 j (mem_univ _)

lemma edge_eq : (m.layout.sampler π).edges = toMass G.inc := by
  have eq : (m.layout.sampler π).edges.w = (toMass G.inc).w := by
    funext e
    have h := m.layout.uniformEdge π (fun i => bit (i=e))
    change (∑ i, (m.layout.sampler π).edges.w i * bit (i=e)) = (toMass G.inc).w e at h
    simpa [bit] using h
  exact congrArg (fun w : {w : P × Q → ℝ // ∀ i, 0 ≤ w i} =>
    (⟨univ,w.val,w.property⟩ : Mass (P × Q)))
    (Subtype.ext (a1:=⟨_,(m.layout.sampler π).edges.pos⟩) (a2:=⟨_,(toMass G.inc).pos⟩) eq)

lemma ord_eq : (m.layout.sampler π).ord v = (m.layout.sampler (Partition.start Q)).ord v := by
  rw [Sampler.ord,Sampler.ord,edge_eq,edge_eq]; rfl

def pick (p : Mass ℝ) (h : p.total = 1) : Core p tau :=
  (coreExists h (τ:=tau) (by norm_num [tau]) (by norm_num [tau])).some

lemma core_eq (f : ∀ p : Mass ℝ, Core p tau → ℝ) :
    f _ (core m π v) = f _ (core m (Partition.start Q) v) := by
  have a (p p' : Mass ℝ) (h : p.total = 1) (h' : p'.total = 1) (e : p=p') :
      f _ (pick p h) = f _ (pick p' h') := by subst p'; rfl
  exact a _ _ ((m.layout.sampler π).ord_one v)
    ((m.layout.sampler (Partition.start Q)).ord_one v) (ord_eq m π v)

lemma med_eq : median m π v = median m (Partition.start Q) v :=
  core_eq m π v (fun _ c => c.m)

lemma major_eq : major m π v = major m (Partition.start Q) v := by
  unfold major; rw [med_eq m π]

lemma independent :
    fullWindow m.layout π v = fullWindow m.layout (Partition.start Q) v := by
  rw [window,window,L,R,L,R]
  have a : (core m π v).L = (core m (Partition.start Q) v).L := core_eq m π v (fun _ c => c.L)
  have b : (core m π v).R = (core m (Partition.start Q) v).R := core_eq m π v (fun _ c => c.R)
  rw [a,b]

lemma size : Paths.T m π ≤ (m.S+1)/tau := by
  have h (u : Index m.K) : tau*(R m π u - L m π u) ≤
      (∫ s, m.f u s) + arch 1 u := by
    have i := (core m π u).length ((m.layout.sampler π).ord_one u)
    have fe : minority ((m.layout.sampler π).ord u) = m.f u :=
      funext fun s => m.layout.edgeMinority π u s
    rw [fe] at i
    unfold L R
    have p : 2*tau*arch 100 u ≤ arch 1 u := by cases u <;> norm_num [arch,tau]
    linarith
  have t := (weights m.primes).mono h
  rw [Mass.mul,Mass.add,archAverage,mul_comm] at t
  exact (le_div_iff₀ tau_pos).mpr t

end RichCircles.Quant.QWin
end
