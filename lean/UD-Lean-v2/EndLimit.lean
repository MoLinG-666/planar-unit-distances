module
public import EndSpace

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}
open SiteData Pick
variable {b : ℝ} (r : Run b)

variable {H : ℝ}
lemma rateZero {τ η s w : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => rate H (zRate H (η n) (τ n) (s n)) (s n) (w n)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => zRate H (η n) (τ n) (s n)) atTop (𝓝 0) := by
    simpa only [zRate,mul_zero,add_zero] using!
      ((he.const_mul (2*H)).add (ht.const_mul (2*H))).add (hs.const_mul (2*H*H))
  have q := hw.mul (((hz.const_mul 2).const_add 1).add (hs.const_mul H))
  have d := ((hz.const_mul 4).add (hs.const_mul (4*H))).add q
  simpa only [rate,mul_zero,zero_mul,add_zero] using!
    ((d.const_mul H).add (hz.const_mul 3)).add (hs.const_mul H)

def params (G : Graph P Q) {γ : ℝ} (l : Large H γ) (t : ℝ) (ht : 0 < t) : Params where
  H := H
  δ := 0
  ρ := 0
  τ := t
  η := modulus (normal γ) γ (1/G.dQ) (2*H*t)
  hH := by linarith only [l.H32]
  hd := le_rfl
  hr := le_rfl
  hr1 := zero_le_one
  ht := ht.le
  he := by
    have x : 0 < H := by linarith only [l.H32]
    have := G.posQ
    unfold modulus normal
    positivity

theorem impossible (M : r.Models)
    (s : Tendsto (fun n => (M n).S) atTop atTop)
    (f : Tendsto (fun n => (M n).F/(M n).S) atTop (𝓝 0)) : False := by
  obtain ⟨H,l⟩ := existsLarge (gamma0 r.hb)
  let ε := min 1 (1/(16*sixAnchorConstant))
  have ep : 0 < ε := lt_min zero_lt_one (one_div_pos.mpr (mul_pos (by norm_num) sixAnchorConstant_pos))
  have acc : 16*sixAnchorConstant*ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (mul_pos (by norm_num) sixAnchorConstant_pos)).mp (min_le_right _ _)
  let t := fun n => Real.sqrt (|(M n).F/(M n).S|+tol n)
  have t0 (n) : 0 < t n := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (abs_nonneg _) (tol0 n))
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t,abs_zero,add_zero,Real.sqrt_zero] using! (f.abs.add tolLimit).sqrt
  have hd : Tendsto (fun n => 1/(r.G n).dQ) atTop (𝓝 0) := by
    simp only [one_div];exact r.right.inv_tendsto_atTop
  have hs : Tendsto (fun n => 1/(M n).S) atTop (𝓝 0) := by
    simp only [one_div];exact s.inv_tendsto_atTop
  have he := modulusLimit (C:=normal (gamma b)) (H:=H) (gamma0 r.hb) hd ht
  have limit := rateZero (H:=H) ht he hs (negligible r)
  have hz : 0 < min ((1:ℝ)/32) (slack (gamma b)/4) :=
    lt_min (by norm_num) (div_pos (slack0 (gamma0 r.hb)) (by norm_num))
  suffices ev : ∀ᶠ _n : ℕ in atTop, False from ev.exists.choose_spec
  filter_upwards [room r,hd.eventually (ge_mem_nhds hz),
    s.eventually (eventually_gt_atTop (8*sixAnchorConstant)),
    s.eventually (eventually_ge_atTop (32*H/ε)),
    ht.eventually (ge_mem_nhds (by positivity : (0:ℝ) < 1/(4*Real.sqrt 2))),
    limit.eventually (ge_mem_nhds (by positivity : 0 < ε/64))] with n rm nd big sz ts err
  let p := params (r.G n) l (t n) (t0 n)
  have a : Scale p := ⟨l.H32,t0 n,ts,by change (0:ℝ)+0 ≤ (t n)^2;rw [zero_add];exact sq_nonneg _⟩
  have g : Expansion (r.G n) p := ((r.j n).maxGraph r.hb).expand l nd rfl
  have u : 2*H ≤ ε*(M n).S/16 := by linarith only [(div_le_iff₀ ep).mp sz]
  have bnd : (M n).F/(M n).S ≤ (t n)^2 := by
    have y := tol0 n
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    exact (le_abs_self _).trans (le_add_of_nonneg_right y.le)
  exact noGraph (M n) ep (min_le_left _ _) acc rm big u bnd err g a

end RichCircles.Cuts.Arithmetic.Finish
end
