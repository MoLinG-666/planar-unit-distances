module
public import EndConcentration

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

def good (ε : ℝ) (x : P) (q : Q) := G.edge x q ∧ error M a l (x,q) ≤ ε*M.S/16
variable {ε : ℝ}
lemma mostly (s : 0 < M.S) (e : 0 < ε) (f : M.F / M.S ≤ p.τ^2)
    (r : rate p.H (zRate p.H p.η p.τ (1/M.S)) (1/M.S) (loss G) ≤ ε/64) :
    3/4 ≤ G.inc.E (fun i => bit (good M a l ε i.1 i.2)) := by
  let c := ε*M.S/16
  have hc : 0 < c := by unfold c;positivity
  have h : G.inc.E (fun _ => c) ≤
      G.inc.E (fun i => c*bit (good M a l ε i.1 i.2)+error M a l i) := by
    apply onEdges
    intro x q hx
    dsimp only
    by_cases b : error M a l (x,q) ≤ c
    · rw [bit_of (show good M a l ε x q from ⟨hx,b⟩),mul_one]
      exact le_add_of_nonneg_right (err0 M a l _)
    exact le_add_of_nonneg_of_le (mul_nonneg hc.le (bit_nn _)) (le_of_not_ge b)
  rw [Law.const,Law.add,Law.scale] at h
  apply le_of_mul_le_mul_left _ hc
  have z := (estimate M a l s f).trans (mul_le_mul_of_nonneg_right r s.le)
  unfold c at *
  linarith only [z,h]

def residue (x y : P) (r : M.K) := |val M v r - (U M a v l (.inl x) - U M a v l (.inl y))|
lemma residual {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) :
    (weights M.primes).E (fun v => residue M a v l x y (ratio M (x,q) (y,q))) ≤
      2*Z M a l (x,q)+2*Z M a l (y,q)+2*p.H := by
  have h (v) : residue M a v l x y (ratio M (x,q) (y,q)) ≤
      2*C M a v l (x,q)+2*C M a v l (y,q)+2*arch p.H v := by
    rw [residue,valDiv]
    have b := abs_le.mp (signed M a v l hx)
    have c := abs_le.mp (signed M a v l hy)
    rw [abs_le];constructor <;> linarith only [b.1,b.2,c.1,c.2]
  have k := (weights M.primes).mono h
  simp only [Mass.add,Mass.mul,archAverage] at k
  exact k

lemma limits {x y : P} {q : Q} (hx : good M a l ε x q) (hy : good M a l ε y q)
    (n : x ≠ y) (sz : 2*p.H ≤ ε*M.S/16) (s : 0 < M.S) (e : ε ≤ 1) :
    M.S/4 ≤ RichCircles.h (ratio M (x,q) (y,q)) ∧
    (weights M.primes).E (fun v => residue M a v l x y (ratio M (x,q) (y,q))) ≤ ε*M.S := by
  have bx := hx.2
  have by' := hy.2
  unfold error at bx by'
  dsimp only at bx by'
  have z : 2*Z M a l (x,q)+2*Z M a l (y,q)+2*p.H ≤ ε*M.S := by
    linarith only [bx,by',sz,abs_nonneg (Y M a l (.inr q)-M.S/2),p.hH]
  refine ⟨?_,(residual M a l hx.1 hy.1).trans z⟩
  linarith only [lower M a l hx.1 hy.1 n,bx,by',sz,neg_le_abs (Y M a l (.inr q)-M.S/2),
    abs_nonneg (Y M a l (.inr q)-M.S/2),mul_le_mul_of_nonneg_right e s.le,s]

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
