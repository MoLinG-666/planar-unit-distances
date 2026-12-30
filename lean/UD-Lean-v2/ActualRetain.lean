module
public import ActualWinner
public import ActualCommon
public import ActualField

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
structure Input where
  P : Type
  Q : Type
  [points : Fintype P]
  [centers : Fintype Q]
  [someP : Nonempty P]
  [someQ : Nonempty Q]
  z : P → ℂ
  u : Q → ℂ
  iz : Function.Injective z
  iu : Function.Injective u
  E : P → Q → Prop
  edge : ∀ x q, E x q → ‖z x - u q‖ = 1
  k : ℝ
  rich : 2 ≤ k
  retained : total E = size Q * k
attribute [instance] Input.points Input.centers Input.someP Input.someQ

theorem retain (z : P → ℂ) (u : Q → ℂ) (k : ℕ)
    (h : ∀ q, k ≤ (univ.filter fun x => ‖z x - u q‖ = 1).card) :
    ∃ E : P → Q → Prop, (∀ x q, E x q → ‖z x - u q‖ = 1) ∧
      (∀ q, (univ.filter (fun x => E x q)).card = k) ∧ total E = size Q * k := by
  choose s sub card using fun q => exists_subset_card_eq (h q)
  let E := fun x q => x ∈ s q
  have c (q : Q) : (@Finset.filter P (fun x => E x q) (fun x => Classical.propDecidable _) univ).card = k := by
    apply Eq.trans _ (card q)
    congr 1; ext; simp [E]
  refine ⟨E,fun x q h => (mem_filter.mp (sub q h)).2,c,?_⟩
  rw [totalEq,sum_comm]
  have aux (D : P → Prop) : ∑ x, bit (D x) = ((univ.filter D).card:ℝ) := by simp [bit]
  have e (q : Q) : ∑ x, bit (E x q) = (k:ℝ) := (aux _).trans (congrArg Nat.cast (c q))
  simp only [e,sum_const,card_univ,nsmul_eq_mul]

def gamma (b : ℝ) := 1/(2*(b-1))
lemma gamma0 {b : ℝ} (hb : 2 < b) : 0 < gamma b := one_div_pos.mpr (by linarith)
lemma gamma1 {b : ℝ} (hb : 2 < b) : gamma b ≤ 1 :=
  (div_le_iff₀ (by linarith : 0 < 2*(b-1))).mpr (by linarith)
namespace Input
abbrev N (X : Input) := size X.P
abbrev m (X : Input) := size X.Q
def many (X : Input) (b : ℝ) := X.N^2 ≤ X.m*X.k^b
lemma pos (X : Input) : 0 < X.k := by linarith [X.rich]
lemma initial (X : Input) : 0 < excess X.E := by
  rw [excess,X.retained]
  change 0 < X.m*X.k-X.m
  nlinarith only [X.rich,size0 X.Q]
end Input

structure Choice (X : Input) (b : ℝ) where
  s : Finset X.P
  t : Finset X.Q
  win : Winner X.E (gamma b) s t
lemma choose (X : Input) (b : ℝ) : Nonempty (Choice X b) := by
  obtain ⟨s,t,h⟩ := winner X.initial (gamma b)
  exact ⟨⟨s,t,h⟩⟩
namespace Choice
variable {X : Input} {b : ℝ} (j : Choice X b)
abbrev T := density j.s j.t
abbrev L := excess (subE X.E j.s j.t)
abbrev A := 1/(X.N*j.T)
abbrev C := 1/(X.m*j.T)
abbrev z (x : j.s) := X.z x
abbrev u (q : j.t) := X.u q
instance point : Nonempty j.s := j.win.active.1.to_subtype
instance center : Nonempty j.t := j.win.active.2.to_subtype
lemma injZ : Function.Injective j.z := X.iz.comp Subtype.val_injective
lemma injU : Function.Injective j.u := X.iu.comp Subtype.val_injective
lemma edge (x : j.s) (q : j.t) : subE X.E j.s j.t x q → ‖j.z x - j.u q‖ = 1 := X.edge _ _
variable (hb : 2 < b)
def graph : Graph j.s j.t where
  edge := subE X.E j.s j.t
  dP := j.L * j.A
  dQ := j.L * j.C
  posP := mul_pos j.win.plus (j.win.maximal (gamma0 hb)).ha
  posQ := mul_pos j.win.plus (j.win.maximal (gamma0 hb)).hc
  lowP := (j.win.maximal (gamma0 hb)).delP
  lowQ := (j.win.maximal (gamma0 hb)).delQ
  common := common j.injZ j.injU j.edge
theorem realize : Nonempty (Reduction.Model (j.graph hb)) :=
  Reduction.realize j.z j.u j.injZ j.injU j.edge
lemma upper : (j.graph hb).edges ≤ X.m*X.k := by
  rw [←totalG,←X.retained]
  exact subUpper X.E j.s j.t
lemma maxGraph : Maximal (j.graph hb).edge j.A j.C (gamma b) := j.win.maximal (gamma0 hb)
end Choice
end Pick

end RichCircles.Cuts.Arithmetic
end
