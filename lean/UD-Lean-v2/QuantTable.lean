module
public import QuantRotation
public import QuantDet
public import EndTable
public import QuantNumLabels

@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Cuts Walk Cuts.Arithmetic Cuts.Arithmetic.Finish.SiteData Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (M : Reduction.Model G)

def rot (i : Path P Q) := ratio M (i.2,i.1.2) i.1

def cost (U : P → Index M.K → ℝ) (i : Path P Q) :=
  (weights M.primes).E (fun v =>
    |Real.log ((md v).ab (rot M i)) - U i.2 v + U i.1.1 v|)

def ht (i : Path P Q) := RichCircles.h (rot M i)

lemma cost_pos (U : P → Index M.K → ℝ) (i : Path P Q) : 0 ≤ cost M U i :=
  Mass.nn _ fun _ => abs_nonneg _

lemma upper_height {U : P → Index M.K → ℝ} {X : P → ℝ}
    (h : ∀ x, (weights M.primes).E (fun v => |U x v|) ≤ X x) (i : Path P Q) :
    2*ht M i ≤ 2*mid X i + cost M U i := by
  have u (v) : |val M v (rot M i)| ≤
      |U i.1.1 v| + |U i.2 v| + |Real.log ((md v).ab (rot M i)) - U i.2 v + U i.1.1 v| := by
    unfold Finish.SiteData.val
    rw [abs_neg,abs_le]
    have a := abs_le.mp (le_refl |U i.1.1 v|)
    have b := abs_le.mp (le_refl |U i.2 v|)
    have c := abs_le.mp (le_refl |Real.log ((md v).ab (rot M i)) - U i.2 v + U i.1.1 v|)
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
  have a := (weights M.primes).mono u
  rw [valAbs M (r:=rot M i) (ratio0 M _ _) (cover M _ _), Mass.add,Mass.add] at a
  unfold mid ht cost
  linarith only [a,h i.1.1,h i.2]

omit [Nonempty P] in
lemma path_chord (x r : P) (q : Q) (hx : G.edge x q) (hr : G.edge r q) :
    rot M ((r,q),x) + (rot M ((r,q),x))⁻¹ =
    2-(M.layout.z x-M.layout.z r)*(M.layout.w x-M.layout.w r) := by
  have u := M.layout.nz x q hx
  have w := M.layout.nz r q hr
  have d : M.layout.w x-M.layout.w r = (M.layout.z x-M.layout.u q)⁻¹ -
      (M.layout.z r-M.layout.u q)⁻¹ := by
    rw [←M.layout.reciprocal x q hx,←M.layout.reciprocal r q hr];ring
  simp only [rot,ratio,Layout.diff,hx,hr,ite_true,d,inv_div]
  field_simp
  ring

namespace Candidate
open MaxGraph
variable {X : Pick.Input} {j : Pick.Choice X selector} (a : Candidate X j)
include a

lemma k_min : 100 ≤ X.k := by
  have h : 100 ≤ tStar := by norm_num [tStar]
  exact h.trans ((le_self_pow₀ (by linarith) (show 300 ≠ (0:ℕ) by decide)).trans a.rich)

lemma minimum : 8192 ≤ (MaxGraph.G j).dP := by
  have h := a.k_min
  have hp : 0 < X.k := X.pos
  apply le_trans _ a.degrees.dP
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ X.k^2*X.k^4 := by gcongr; nlinarith
    _ = X.k^((6:ℕ):ℝ) := by rw [Real.rpow_natCast]; ring
    _ ≤ X.k^(6*tStar^3) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [tStar])
    _ ≤ X.N := a.range

theorem no_usable (m : Reduction.Model (MaxGraph.G j)) (u : j.s → Index m.K → ℝ)
    (big : 50000 < m.S) (successes :
      0.2 ≤ (MaxGraph.G j).μ.E (success (MaxGraph.G j) (usable m.S (ht m) (cost m u)))) :
    False := by
  let φ : m.K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace m.K)).embedding
  let T := plane m φ
  have n : (Fintype.card j.s:ℝ) ≤ X.N := by
    rw [Fintype.card_coe]
    exact Nat.cast_le.mpr (card_le_univ _)
  obtain ⟨A,b,ib,det,mark⟩ := common_columns _ _ T a.k_min n a.range a.degrees.dP
    a.minimum a.degrees.dQ a.degrees.atom successes
  have ex (i : A) (j : J) := (mark _ i.property j).2
  choose q e using ex
  let z (i : A) (l : J) := rot m ((b l,q i l),i)
  have ch : Split.ChordData φ z (fun i : A => T.atP i) (fun l => T.atP (b l)) := by
    intro i l
    have t := congrArg φ (path_chord m _ _ _ (e i l).1 (e i l).2.1)
    simp only [map_add,map_inv₀,map_ofNat,map_mul,map_sub] at t
    exact t
  exact sixAnchorsContradiction (U:=fun i : A => u i.val) (V:=fun j => u (b j))
    (E₀:=0.0027*m.S) (b:=fun j => T.atP (b j)) (T.iz.comp ib) det ch
    (fun i l => ratio0 m _ _) (fun i l => cover m _ _)
    (fun i l => (e i l).2.2.2) big le_rfl (fun i l => (e i l).2.2.1)

end Candidate
end RichCircles.Quant
end
