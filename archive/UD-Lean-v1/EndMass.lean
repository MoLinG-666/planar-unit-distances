module
public import EndTwo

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

variable (l : Expansion G p)

def Y (i : P ⊕ Q) := (weights M.primes).E fun v => H M a v l i
def Z (e : P × Q) := (weights M.primes).E fun v => C M a v l e
lemma Y0 (i : P ⊕ Q) : 0 ≤ Y M a l i :=
  Mass.nn _ fun v => integral_nonneg (W0 M a v l i)
lemma Z0 (e : P × Q) : 0 ≤ Z M a l e :=
  Mass.nn _ fun v => integral_nonneg (J0 M a v l e)

lemma coTotal : G.inc.E (Z M a l) ≤ 2*p.H*p.η * M.S + 2*p.H/p.τ * M.F + 2*p.H*p.H := by
  have k := (weights M.primes).mono fun v => coBound M a v l
  rw [swapLaw (weights M.primes) G.inc (fun v => C M a v l)] at k
  simp only [Mass.add,Mass.mul,archAverage] at k
  exact k

lemma avgAbs {T : Type} (m : Mass T) {f g : T → ℝ} (b : ∀ i, |f i| ≤ g i) :
    |m.E f| ≤ m.E g := by
  rw [abs_le]
  refine ⟨?_,m.mono fun i => (abs_le.mp (b i)).2⟩
  have u := m.mono (fun i => show (-1)*g i ≤ f i by simpa using (abs_le.mp (b i)).1)
  rw [Mass.mul,neg_one_mul] at u;exact u

lemma formulaS : G.inc.E (fun e => |ord M v e-med M a v|) = ∫ s,M.f v s := by
  have k := exchange G.inc (dev M a v) (fun e => (stepIntegral _ _).1.abs)
  simp_rw [←eqF M a]
  rw [k.2]
  apply Law.congr
  intro e
  simpa only [Real.norm_eq_abs,dev] using (absStep (ord M v e) (med M a v)).symm

def both (R : P ⊕ Q → ℝ) (e : P × Q) := R (.inl e.1) + R (.inr e.2)
lemma total : |M.S-G.inc.E (both (Y M a l))| ≤ 2*G.inc.E (Z M a l)+p.H := by
  let T := fun v e => |ord M v e-med M a v|
  have b : M.S = G.inc.E (fun e => (weights M.primes).E fun v => T v e) := by
    rw [←swapLaw _ _ T]
    exact Mass.cong _ fun v => (formulaS M a v).symm
  have h (x : P) (q : Q) (he : G.edge x q) :
      |(weights M.primes).E (fun v => T v (x,q)) - both (Y M a l) (x,q)| ≤
      2*Z M a l (x,q)+p.H := by
    have u := avgAbs (weights M.primes) (fun v => deviation M a v l he)
    simp only [Mass.add,Mass.mul,Mass.sub,archAverage] at u
    exact u
  let D := fun e => (weights M.primes).E (fun v => T v e) - both (Y M a l) e
  have k : G.inc.E D ≤ G.inc.E (fun e => 2*Z M a l e+p.H) :=
    onEdges fun x q he => (abs_le.mp (h x q he)).2
  have g : G.inc.E (fun e => (-1)*(2*Z M a l e+p.H)) ≤ G.inc.E D :=
    onEdges fun x q he => by rw [neg_one_mul];exact (abs_le.mp (h x q he)).1
  rw [Law.scale,neg_one_mul] at g
  simp only [D,Law.add,Law.scale,Law.const,Law.sub] at k g
  rw [b];exact abs_le.mpr ⟨g,k⟩

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
