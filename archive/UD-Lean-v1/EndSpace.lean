module
public import EndTable

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}
open SiteData Pick
variable {b : ℝ} (r : Run b)

lemma leftGrowth : Tendsto (fun n => (r.G n).dP) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [r.right.eventually (eventually_ge_atTop 1),r.sparse (b+1),
    r.grow.eventually (eventually_ge_atTop t)] with n hd hn hk
  have k := (r.X n).pos
  rw [Real.rpow_add k,Real.rpow_one,mul_comm] at hn
  exact hk.trans (((le_div_iff₀ (by positivity)).mpr hn).trans ((r.j n).pointBound r.hb (r.many n) hd))

lemma room : ∀ᶠ n in atTop, Space (r.G n) := by
  filter_upwards [r.right.eventually (eventually_ge_atTop 4112),
    (leftGrowth r).eventually (eventually_ge_atTop 2048),
    r.grow.eventually (eventually_ge_atTop 48),
    r.sparse (((b+1)*(Split.depth:ℝ)+1)+b)] with n hd hp h hn
  let X := r.X n
  let d := (r.G n).dP
  have k : 0 < X.k := X.pos
  have m : X.N/X.k^b ≤ d := (r.j n).pointBound r.hb (r.many n) (by linarith only [hd])
  have t : 48 ≤ X.k := h
  have c : (Fintype.card (r.j n).s:ℝ) ≤ X.N := by
    rw [Fintype.card_coe]
    exact_mod_cast (card_le_univ (r.j n).s)
  refine ⟨hd,hp,X.k^(b+1),Real.one_le_rpow (by linarith only [t]) (by linarith only [r.hb]),?_,?_⟩
  · rw [Real.rpow_add k,Real.rpow_one]
    apply c.trans
    apply ((div_le_iff₀ (by positivity)).mp m).trans
    have z := mul_le_mul_of_nonneg_left (show 16 ≤ X.k by linarith only [t])
      (mul_nonneg (show 0 ≤ d from (r.G n).posP.le) (by positivity : 0 ≤ X.k^b))
    change _ ≤ d/16*_
    linarith only [z]
  · change X.k^(((b+1)*(Split.depth:ℝ)+1)+b) ≤ X.N at hn
    rw [Real.rpow_add k,Real.rpow_add k,Real.rpow_one,Real.rpow_mul k.le,Real.rpow_natCast] at hn
    have u := ((le_div_iff₀ (show 0 < X.k^b by positivity)).mpr hn).trans m
    have z := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (X.k^(b+1))^Split.depth)
    change _ ≤ d/8
    linarith only [z,u]

lemma negligible : Tendsto (fun n => loss (r.G n)) atTop (𝓝 0) := by
  simpa only [loss,Pi.inv_apply,one_div,add_zero] using (leftGrowth r).inv_tendsto_atTop.add r.right.inv_tendsto_atTop

end RichCircles.Cuts.Arithmetic.Finish
end
