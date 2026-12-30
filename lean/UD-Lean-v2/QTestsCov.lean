module
public import QuantRemaining

/-! Interpret the two-path identity as a linear functional of the
point-centre kernel.  This lets us commute arbitrary integrated finite
pattern measures past the signed discrepancy. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns Finset RichCircles.Quant.Vector
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 800000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P]
    (G : Graph P Q) (π : Partition Q)

def score (i : PartitionBits (P ⊕ Q)) :=
  G.paths π (fun x => i (.inl x)) (fun q => i (.inr q)) pathScore

def cov (k : P → Q → ℝ) :=
  G.inc.E fun e => (G.points e.2).E fun x => (G.group π e).E (k x) - k x e.2

lemma cov_sub (k l : P → Q → ℝ) :
    cov G π (fun p q => k p q-l p q) = cov G π k - cov G π l := by
  unfold cov
  rw [←Law.sub]
  apply Law.congr
  intro e
  rw [←Law.sub]
  apply Law.congr
  intro p
  rw [Law.sub]; ring

lemma cov_add (k l : P → Q → ℝ) :
    cov G π (fun p q => k p q+l p q) = cov G π k + cov G π l := by
  unfold cov
  rw [←Law.add]
  apply Law.congr
  intro e
  rw [←Law.add]
  apply Law.congr
  intro p
  rw [Law.add]; ring

lemma swap_mass {I X : Type} [Fintype X] (μ : Mass I) (ν : Law X) (f : I → X → ℝ) :
    ν.E (fun x => μ.E (fun i => f i x)) = μ.E (fun i => ν.E (f i)) := by
  simpa only [toMass_E] using (μ.swap (toMass ν) f).symm

lemma cov_mass {I : Type} (μ : Mass I) (k : I → P → Q → ℝ) :
    cov G π (fun p q => μ.E (fun i => k i p q)) = μ.E (fun i => cov G π (k i)) := by
  unfold cov
  rw [←swap_mass]
  refine G.inc.congr fun e => ?_
  rw [←swap_mass]
  refine (G.points e.2).congr fun x => ?_
  rw [Mass.sub,swap_mass _ _ (fun i => k i x)]

lemma cov_col (b : Q → ℝ) (h : ∀ q, |b q| ≤ 1) : cov G π (fun _ => b) = 0 := by
  have hh := G.groupZero π b h (fun _ _ => 1)
  simp only [one_mul,Law.sub] at hh
  simp only [cov,Law.const,Law.sub]
  linarith only [hh]

lemma cov_row (b : P → ℝ) : cov G π (fun p _ => b p) = 0 := by
  simp only [cov,Law.const,sub_self]

lemma cov_signed (g : P → ℝ) (b : Q → ℝ) (hb : ∀ q, |b q| ≤ 1) :
    cov G π (fun x q => g x * b q) = G.paths π g b signed -
    (1/2)*G.inc.E (fun e => (G.m g e.2 - G.n π b e)^2) := by
  rw [G.signedIdentity π g b hb]
  let u := π.mean G.κ (G.m g)
  have h := G.groupZero π b hb (fun _ y => -u y)
  rw [←sub_eq_zero,←h]
  unfold cov
  rw [←Law.sub]
  apply Law.congr
  intro e
  change (G.points e.2).E (fun x => (G.group π e).E (fun q => g x * b q) - g x * b e.2) -
    (G.m g e.2-u (π.tag e.2)) * (G.n π b e-b e.2) = -u _ * (b _ - (G.group π e).E b)
  simp only [Law.scale,Law.sub,Law.right,Graph.m,Graph.n]
  ring

lemma cov_bit (i : PartitionBits (P ⊕ Q)) :
    cov G π (fun p q => bit (i (.inl p) = i (.inr q))) =
      score G π i - 1/2*gap G π i := by
  let L := (P ⊕ Q → Bool)
  let f (p : P) := i (.inl p)
  let b (q : Q) := i (.inr q)
  have k : (fun p q => bit (i (.inl p) = i (.inr q))) =
      fun p q => (toMass (signs L)).E (fun z => sign z (f p) * sign z (b q)) := by
    ext p q
    rw [toMass_E,signPair];rfl
  rw [k,cov_mass _ _ _ (fun z p q => sign z (f p) * sign z (b q)),toMass_E]
  unfold score gap
  rw [←G.recoverScore π f b,←G.recoverGap π f b,←Law.scale,←Law.sub]
  exact Law.congr _ fun z => cov_signed G π (sign z ∘ f) (sign z ∘ b) (fun q => signBound z _)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma cross_as_cov (u : P → H) (f : Q → H) :
    cross G π u f = cov G π (fun x q => ⟪u x,f q⟫) := by
  let M := mean G u
  let N := fun e : P × Q => groupMean G π e.1 f (π.tag e.2)
  let A := fun e : P × Q => groupMean G π e.1 M (π.tag e.2)
  have hz : G.inc.E (fun e => ⟪f e.2 - N e,A e⟫) = 0 := by
    refine Eq.trans (G.μ.congr (g := fun _ => 0) ?_) (G.μ.const 0)
    exact fun p => group_orthogonal G π p f (groupMean G π p M)
  unfold cov
  rw [←add_zero (G.inc.E _),←hz]
  unfold cross Vector.residual
  rw [←Law.add]
  apply Layout.incCongr
  intro x q h
  have pt (p : P) : (G.group π (x,q)).E (fun r => ⟪u p,f r⟫) = ⟪u p,N (x,q)⟫ := by
    rw [G.groupEval π x q h _,←real_inner_comm (u p) (N (x,q))]
    unfold N
    rw [groupMean_inner]
    exact congrArg (fun b => π.mean (G.centers x) b (π.tag q)) (funext fun _ => real_inner_comm _ _)
  have a : (G.points q).E (fun p => (G.group π (x,q)).E (fun r => ⟪u p,f r⟫) - ⟪u p, f q⟫) =
      ⟪M q,N (x,q) - f q⟫ := by
    simp_rw [pt,←inner_sub_right]
    change ∑ p, G.toP q p * ⟪u p,N (x,q)-f q⟫ = _
    simp only [M,mean,sum_inner,real_inner_smul_left]
  change ⟪M q-A (x,q),N (x,q)-f q⟫ = _ + ⟪f q-N (x,q),A (x,q)⟫
  rw [a,inner_sub_left,←real_inner_comm (f q-N (x,q)) (A (x,q)),←neg_sub (N (x,q)) (f q),inner_neg_right]
  ring

end RichCircles.Quant.Tests
end
