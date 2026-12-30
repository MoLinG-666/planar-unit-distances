module
public import EndMass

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

lemma atQ {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q)
    (hn : M.layout.diff (x,q) ≠ M.layout.diff (y,q)) :
    Dist v M.layout.Z M.layout.U (.inl x) (.inr q) (.inl y)
      ((sam M).jump v ⟨((x,q),(y,q)),hn⟩) := by
  apply distances
  · change M.layout.z x - M.layout.u q = M.layout.diff (x,q)
    rw [Layout.diff,ite_eq_left hx]
  · change M.layout.z y - M.layout.u q = M.layout.diff (y,q)
    rw [Layout.diff,ite_eq_left hy]
  · change M.layout.w x - M.layout.b q = (M.layout.diff (x,q))⁻¹
    rw [Layout.diff,ite_eq_left hx,M.layout.reciprocal x q hx]
  · change M.layout.w y - M.layout.b q = (M.layout.diff (y,q))⁻¹
    rw [Layout.diff,ite_eq_left hy,M.layout.reciprocal y q hy]

lemma atP {x : P} {q r : Q} (hx : G.edge x q) (hy : G.edge x r)
    (hn : M.layout.diff (x,q) ≠ M.layout.diff (x,r)) :
    Dist v M.layout.Z M.layout.U (.inr q) (.inl x) (.inr r)
      ((sam M).jump v ⟨((x,q),(x,r)),hn⟩) := by
  apply revertSigns
  apply distances
  · change -M.layout.u q - -M.layout.z x = M.layout.diff (x,q)
    rw [Layout.diff,ite_eq_left hx];ring
  · change -M.layout.u r - -M.layout.z x = M.layout.diff (x,r)
    rw [Layout.diff,ite_eq_left hy];ring
  · change -M.layout.b q - -M.layout.w x = (M.layout.diff (x,q))⁻¹
    rw [Layout.diff,ite_eq_left hx,←M.layout.reciprocal x q hx];ring
  · change -M.layout.b r - -M.layout.w x = (M.layout.diff (x,r))⁻¹
    rw [Layout.diff,ite_eq_left hy,←M.layout.reciprocal x r hy];ring

lemma zeroBase (i : (sam M).Path) :
    (weights M.primes).E (fun v => ((sam M).jump v i).base) = 0 := (sam M).formula i

lemma atCenter {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) (ne : x ≠ y) :
    2*Y M a l (.inr q) ≤ Y M a l (.inl x)+Y M a l (.inl y)+
      2*Z M a l (x,q)+2*Z M a l (y,q)+4*p.H := by
  have hn := (not_congr (M.layout.sameP hx hy)).mpr ne
  have k := (weights M.primes).mono fun v => firstStar M a v l hn
    (atQ M v hx hy hn) (fun _ => rfl) (fun _ => rfl)
  simp only [Mass.add,Mass.mul,zeroBase,archAverage,mul_zero,add_zero] at k
  exact k

lemma atPoint {x : P} {q r : Q} (hx : G.edge x q) (hy : G.edge x r) (ne : q ≠ r) :
    2*Y M a l (.inl x) ≤ Y M a l (.inr q)+Y M a l (.inr r)+
      2*Z M a l (x,q)+2*Z M a l (x,r)+4*p.H := by
  have hn := (not_congr (M.layout.sameQ hx hy)).mpr ne
  have k := (weights M.primes).mono fun v => firstStar M a v l hn
    (atP M v hx hy hn) (fun _ => by simp [joint,co,and_comm]) (fun _ => by simp [joint,co,and_comm])
  simp only [Mass.add,Mass.mul,zeroBase,archAverage,mul_zero,add_zero] at k
  exact k

def ratio (e f : P × Q) := M.layout.diff e / M.layout.diff f
omit [Nonempty P] in
lemma ratio0 (e f : P × Q) : ratio M e f ≠ 0 := div_ne_zero (M.layout.diffNZ _) (M.layout.diffNZ _)
lemma cover (e f : P × Q) : Covers M.primes (ratio M e f) := by
  intro w hw
  have z (i) : w (M.layout.diff i) = 1 := (sam M).edgeCover i w hw
  rw [ratio,map_div₀,z,z,div_one]
def val (r : M.K) := -Real.log ((md v).ab r)
lemma valDiv (e f : P × Q) : val M v (ratio M e f) = ord M v e-ord M v f := by
  have n (i) := ((md v).ab.pos (M.layout.diffNZ i)).ne'
  rw [val,ratio,map_div₀,Real.log_div (n _) (n _),neg_sub']
  rfl
lemma valAbs {r : M.K} (hr : r ≠ 0) (hc : Covers M.primes r) :
    (weights M.primes).E (fun v => |val M v r|) = 2*RichCircles.h r := by
  simp only [val,abs_neg,twiceHeight _ hr hc]
lemma lower {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) (ne : x ≠ y) :
    2*Y M a l (.inr q) ≤ 2*RichCircles.h (ratio M (x,q) (y,q))+
      2*Z M a l (x,q)+2*Z M a l (y,q)+4*p.H := by
  have hn := (not_congr (M.layout.sameP hx hy)).mpr ne
  have k := (weights M.primes).mono fun v => secondStar M a v l hx hy hn (atQ M v hx hy hn)
  simp only [Mass.add,Mass.mul,zeroBase,archAverage,mul_zero,add_zero,←valDiv,
    valAbs M (ratio0 M _ _) (cover M _ _)] at k
  exact k

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
