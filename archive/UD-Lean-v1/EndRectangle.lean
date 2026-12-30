module
public import EndGood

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

variable {ε : ℝ}
structure Entry (x y : P) (r : M.K) (ε : ℝ) : Prop where
  nz : r ≠ 0
  sup : Covers M.primes r
  chord : r+r⁻¹ = 2-(M.layout.z x-M.layout.z y)*(M.layout.w x-M.layout.w y)
  big : M.S/4 ≤ RichCircles.h r
  small : (weights M.primes).E (fun v => residue M a v l x y r) ≤ ε*M.S

lemma entry {x y : P} (m : Split.mark (good M a l ε) x y)
    (sz : 2*p.H ≤ ε*M.S/16) (s : 0 < M.S) (e : ε ≤ 1) :
    ∃ r, Entry M a l x y r ε := by
  obtain ⟨n,q,hx,hy⟩ := m
  obtain ⟨b,c⟩ := limits M a l hx hy n sz s e
  refine ⟨_,ratio0 M (x,q) (y,q),cover M _ _,?_,b,c⟩
  have u := M.layout.nz x q hx.1
  have w := M.layout.nz y q hy.1
  have d : M.layout.w x-M.layout.w y = (M.layout.z x-M.layout.u q)⁻¹ -
      (M.layout.z y-M.layout.u q)⁻¹ := by
    rw [←M.layout.reciprocal x q hx.1,←M.layout.reciprocal y q hy.1];ring
  simp only [ratio,Layout.diff,hx.1,hy.1,ite_true,d,inv_div]
  field_simp
  ring

lemma rectangle {x y j k : P} {r t u w : M.K}
    (b : Entry M a l x j r ε) (c : Entry M a l y k t ε)
    (d : Entry M a l x k u ε) (e : Entry M a l y j w ε) :
    RichCircles.h ((r*t)/(u*w)) ≤ 2*ε*M.S := by
  have n := div_ne_zero (mul_ne_zero b.nz c.nz) (mul_ne_zero d.nz e.nz)
  have sup : Covers M.primes ((r*t)/(u*w)) := by
    intro v hv
    rw [map_div₀,map_mul,map_mul,b.sup v hv,c.sup v hv,d.sup v hv,e.sup v hv,one_mul,div_one]
  have rel (v) : val M v ((r*t)/(u*w)) = val M v r + val M v t - val M v u - val M v w := by
    have o (z : M.K) (n : z ≠ 0) := ((md v).ab.pos n).ne'
    rw [val,map_div₀,Real.log_div (o _ (mul_ne_zero b.nz c.nz)) (o _ (mul_ne_zero d.nz e.nz)),
      map_mul,map_mul,Real.log_mul (o _ b.nz) (o _ c.nz),Real.log_mul (o _ d.nz) (o _ e.nz)]
    unfold val;ring
  have err (v) : |val M v ((r*t)/(u*w))| ≤ residue M a v l x j r + residue M a v l y k t +
      residue M a v l x k u + residue M a v l y j w := by
    let f := fun (z : M.K) (i h : P) => val M v z - (U M a v l (.inl i)-U M a v l (.inl h))
    rw [rel,show val M v r + val M v t - val M v u - val M v w =
      f r x j + f t y k - f u x k - f w y j by unfold f;ring]
    exact (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left
      (abs_add_le _ _) _)) _)
  have g := (weights M.primes).mono err
  rw [valAbs M n sup,Mass.add,Mass.add,Mass.add] at g
  linarith only [g,b.small,c.small,d.small,e.small]

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
