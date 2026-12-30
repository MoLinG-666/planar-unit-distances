module
public import QTailEdge
public import QRestoreScore

/-! Height comparison on actual stars, with no distinctness restriction. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tail
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc QWin Finset
open Paths ActualGrid
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
set_option linter.unusedSectionVars false

lemma height_at (x y : P) (q : Q) (s : ℝ) :
    2 * W m π v (.inr q) s ≤
    |delta (ord m π v (x,q)) (ord m π v (y,q)) s| +
    (2*Jt m π v (x,q) s + badAt m π v (x,q) s) +
    (2*Jt m π v (y,q) s + badAt m π v (y,q) s) +
    2*(major m π v s).E (testScore (.inl x) (.inr q) (.inl y)) := by
  let e := (x,q)
  let f := (y,q)
  have k (i : Lab P Q) : 2*miss G (.inr q) i ≤ |dev m π v e s-dev m π v f s| +
      (2*both G e i + |dis e i-dev m π v e s|) +
      (2*both G f i + |dis f i-dev m π v f s|) +
      2*testScore (.inl x) (.inr q) (.inl y) i := Finish.local2 _ _ _ _ _ _
  have g := (major m π v s).mono k
  simp only [Mass.mul,Mass.add,Mass.const,major_total,mul_one] at g
  have r : |dev m π v e s-dev m π v f s| ≤ |delta (ord m π v e) (ord m π v f) s| := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    simp only [delta,sub_sub_sub_cancel_right,le_refl]
  exact g.trans (add_le_add_left (add_le_add (add_le_add r (add_le_add_right (dif_le m π v s e) _))
    (add_le_add_right (dif_le m π v s f) _)) _)


private lemma integrate_height {w d a b c r t : ℝ → ℝ} {S : Set ℝ}
    (hw : Integrable w) (hd : Integrable d) (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hr : Integrable r) (ht : Integrable t)
    (le : ∀ s, 2*w s ≤ |d s| + (2*a s+b s) + (2*c s+r s) + 2*t s) :
    2*(∫ s in S, w s) ≤ (∫ s, ‖d s‖) + (2*(∫ s in S, a s)+(∫ s in S, b s)) +
       (2*(∫ s in S, c s)+(∫ s in S, r s)) + 2*(∫ s in S, t s) := by
  have k := integral_mono (μ:=volume.restrict S) (f:=fun s => 2*w s)
    (g:=fun s => |d s| + (2*a s+b s) + (2*c s+r s) + 2*t s)
    (hw.const_mul 2).integrableOn
    (((hd.abs.add ((ha.const_mul 2).add hb)).add ((hc.const_mul 2).add hr)).add
      (ht.const_mul 2)).integrableOn le
  have A := (ha.const_mul 2).add hb
  have B := (hc.const_mul 2).add hr
  erw [integral_const_mul,integral_add ((hd.abs.add A).add B).integrableOn
    (ht.const_mul _).integrableOn,integral_add (hd.abs.add A).integrableOn B.integrableOn,
    integral_add hd.abs.integrableOn A.integrableOn] at k
  simp only [Pi.add_apply,integral_add (ha.const_mul 2).integrableOn hb.integrableOn,
    integral_add (hc.const_mul 2).integrableOn hr.integrableOn,integral_const_mul] at k
  have u := setIntegral_le_integral (s:=S) hd.abs (Filter.Eventually.of_forall (fun s => abs_nonneg (d s)))
  simp only [Real.norm_eq_abs]
  exact k.trans (add_le_add_left (add_le_add_left (add_le_add_left u _) _) _)


lemma height_place (h : High G) {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) :
    2 * (∫ s in out m π v, W m π v (.inr q) s) ≤
    |Finish.SiteData.val m v (rot m ((x,q),y))| +
    (2*(∫ s in out m π v, Jt m π v (x,q) s) + (∫ s in out m π v, badAt m π v (x,q) s)) +
    (2*(∫ s in out m π v, Jt m π v (y,q) s) + (∫ s in out m π v, badAt m π v (y,q) s)) +
    2*(∫ s in out m π v, (major m π v s).E (testScore (.inl x) (.inr q) (.inl y))) := by
  have a := integrate_height (S:=out m π v) (Wint m π v h (.inr q))
    (stepIntegral (ord m π v (x,q)) (ord m π v (y,q))).1
    (Jint m π v h (x,q)) (bad_int m π v hx) (Jint m π v h (y,q)) (bad_int m π v hy)
    (integr m π v h (test_ok (.inl x) (.inr q) (.inl y))) (height_at m π v x y q)
  rw [absStep,abs_sub_comm] at a
  rw [rot,Finish.SiteData.valDiv]
  exact a

lemma heights (h : High G) {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) :
    2*Y G (allM m π) q ≤ 2*ht m ((x,q),y) +
      (2*C G (allM m π) (x,q)+Paths.failure m π (x,q)) +
      (2*C G (allM m π) (y,q)+Paths.failure m π (y,q)) +
      2*tails m π (.inl x) (.inr q) (.inl y) := by
  have a := (weights m.primes).mono fun u => height_place m π u h hx hy
  simp only [Mass.add,Mass.mul] at a
  rw [rot,Finish.SiteData.valAbs m (Finish.SiteData.ratio0 m _ _) (Finish.SiteData.cover m _ _)] at a
  rw [Y,C,C,pool_E m π h _ (miss_ok _),pool_E m π h _ (both_ok _),pool_E m π h _ (both_ok _)]
  exact a

lemma data (h : High G) :
    Restore.Data m π (X G (allM m π)) (Y G (allM m π)) (C G (allM m π)) where
  nnX := X0 _
  nnY := Y0 _
  nnC := C0 _
  size := xy_all m π h
  linear x q y := by rw [←tail_eq m π h]; exact linearP _ _ _ _
  linear₂ q x r := by rw [←tail_eq m π h]; exact linearQ _ _ _ _
  heights hx hy := heights m π h hx hy

end RichCircles.Quant.Tail
end
