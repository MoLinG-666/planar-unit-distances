module
public import ActualExpansion

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Edge
variable {T : Type}
def penal (a b : ℝ) := b/2-a/2-a*b
lemma penalty {X : Type} (x y : X) (i j k c : T) :
    penal (bit (i≠c)) (bit (j≠c)) + penal (bit (k≠c)) (bit (j≠c)) -
    bit (j≠c)*eqScore x y ≤ Walk.off x y (Walk.pathScore i j k) := by
  have low (a b : T) : 1-bit (a≠c)-bit (b≠c) ≤ eqScore a b := by
    have z : 0 ≤ eqScore a b := bit_nn _
    by_cases ha : a = c <;> by_cases hb : b = c
    · simp [ha,hb,eqScore,bit]
    all_goals simp [ha,hb,bit] at z ⊢; linarith
  have up (a b : T) : eqScore a b ≤ 1-bit (a≠c)-bit (b≠c)+2*bit (a≠c)*bit (b≠c) := by
    have z : eqScore a b ≤ 1 := bit_le _
    by_cases ha : a = c <;> by_cases hb : b = c
    · simp [ha,hb,eqScore,bit]
    · simp [ha,hb,Ne.symm hb,eqScore,bit]
    · simp [ha,hb,eqScore,bit]
    · simp only [bit_of ha,bit_of hb]; linarith
  unfold penal
  by_cases h : x=y
  · rw [Walk.off,ite_eq_left h,eqScore,ite_eq_left h]
    linarith only [bit_nn (i≠c),bit_nn (k≠c),mul_nonneg (bit_nn (i≠c)) (bit_nn (j≠c)),
      mul_nonneg (bit_nn (k≠c)) (bit_nn (j≠c))]
  · rw [Walk.off,ite_eq_right h,eqScore,ite_eq_right h,Walk.pathScore]
    have h' : eqScore j k = eqScore k j := by simp [eqScore,eq_comm]
    rw [h'];linarith only [low i k,up i j,up k j]

lemma avP (G : Graph P Q) (f : P × Q → ℝ) :
    G.inc.E (fun e => (G.points e.2).E (fun y => f (y,e.2))) = G.inc.E f := by
  rw [G.byCenter,G.byCenter f];simp only [Law.const]

lemma tails (G : Graph P Q) (π : Partition Q) (f : P → T) (g : Q → T) (c : T)
    (hr : 1/G.dQ + (π.size:ℝ)/G.dP ≤ p.ρ) :
    -2*boxMass G (fun x => f x ≠ c) (fun q => g q ≠ c) -
     p.ρ*mass G (fun x => f x ≠ c) (fun q => g q ≠ c) ≤ G.distinctScore π f g := by
  let u := fun x => bit (f x ≠ c)
  let v := fun q => bit (g q ≠ c)
  let F := fun e : P × Q => penal (u e.1) (v e.2)
  let H := fun e : P × Q => penal (v e.2) (u e.1)
  let R := fun e : P × Q => v e.2 * (G.points e.2).E (fun y => eqScore e.1 y)
  let S := fun e : P × Q => u e.1 * (G.group π e).E (fun b => eqScore e.2 b)
  have h := G.firstWeighted v (fun _ => bit_nn _)
  have k := G.secondWeighted π u (fun _ => bit_nn _)
  change G.inc.E R ≤ _ at h
  change G.inc.E S ≤ _ at k
  have low : (1/2)*(G.inc.E F + G.inc.E (fun e => (G.points e.2).E (fun y => F (y,e.2))) -
      G.inc.E R + (G.inc.E H + G.inc.E (fun e => (G.group π e).E (fun q => H (e.1,q))) -
      G.inc.E S)) ≤ G.distinctScore π f g := by
    simp only [← G.inc.add,← G.inc.sub,← G.inc.scale]
    apply G.inc.mono
    intro e
    have a := (G.points e.2).mono (fun y => penalty e.1 y (f e.1) (g e.2) (f y) c)
    have b := (G.group π e).mono (fun r => penalty e.2 r (g e.2) (f e.1) (g r) c)
    simp only [Law.sub,Law.add,Law.const,Law.scale] at a b
    exact mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num)
  rw [avP G F,Layout.groupAverage π G H] at low
  have eq : G.inc.E F + G.inc.E H =
      -2*boxMass G (fun x => f x≠c) (fun q => g q≠c) := by
    rw [← Law.add,boxMass,← Law.scale]
    apply G.inc.congr
    intro e
    by_cases a : f e.1=c <;> by_cases b : g e.2=c <;> norm_num [F,H,u,v,penal,bit,a,b]
  rw [massEq]
  have hu := G.μ.nonneg (f := u) (fun _ => bit_nn _)
  have hv := G.κ.nonneg (f := v) (fun _ => bit_nn _)
  have hn := div_nonneg (show (0:ℝ) ≤ π.size by positivity) G.posP.le
  have hp := div_nonneg zero_le_one G.posQ.le
  change -2*_ - p.ρ*(G.μ.E u+G.κ.E v) ≤ _
  linarith only [low,eq,h,k,mul_le_mul_of_nonneg_right hr (add_nonneg hu hv),
    mul_nonneg hn hu,mul_nonneg hn hv,mul_nonneg hp hu,mul_nonneg hp hv]
end Edge

end RichCircles.Cuts.Arithmetic
end
