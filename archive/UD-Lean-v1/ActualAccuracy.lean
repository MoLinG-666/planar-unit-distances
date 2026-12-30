module
public import ActualRates

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]


open Topology
namespace Pick
structure Accurate (G : Graph P Q) (γ δ : ℝ) : Prop where
  pos : 0 < δ
  cap : δ ≤ 1/64
  hd : 1/G.dQ ≤ min (1/32) (slack γ/4)
  rep : 1/G.dQ ≤ δ^4/4
  rate : 1/G.dQ + (2:ℝ)^(G.exponent δ)/G.dP ≤ δ

structure Run (b : ℝ) where
  hb : 2 < b
  X : ℕ → Input
  many : ∀ n, (X n).many b
  grow : Tendsto (fun n => (X n).k) atTop atTop
  sparse : ∀ r : ℝ, ∀ᶠ n in atTop, (X n).k^r ≤ (X n).N
  j : ∀ n, Choice (X n) b
variable {b : ℝ}
namespace Run
variable (r : Run b)
abbrev G (n : ℕ) := (r.j n).graph r.hb
lemma right : Tendsto (fun n => (r.G n).dQ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [r.grow.eventually (eventually_ge_atTop (64*t^2/factor b))] with n hn
  have h := (div_le_iff₀ (factor0 b)).mp hn
  have k := (r.j n).qbound r.hb (r.many n)
  change factor b * (r.X n).k ≤ 64*(r.G n).dQ^2 at k
  have q : t^2 ≤ (r.G n).dQ^2 := by linarith only [h,k]
  exact le_of_sq_le_sq q (r.G n).posQ.le

lemma fixed {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/64) :
    ∀ᶠ n in atTop, Accurate (r.G n) (gamma b) δ := by
  have hv : Tendsto (fun n => 1/(r.G n).dQ) atTop (𝓝 0) := by
    simp only [one_div]; exact r.right.inv_tendsto_atTop
  have hz : 0 < min ((1:ℝ)/32) (slack (gamma b)/4) :=
    lt_min (by norm_num) (div_pos (slack0 (gamma0 r.hb)) (by norm_num))
  filter_upwards [r.right.eventually (eventually_ge_atTop 1),
    r.grow.eventually (eventually_ge_atTop (2/δ)),r.sparse ((b+3)*power δ+b+1),
    hv.eventually (ge_mem_nhds hz),hv.eventually (ge_mem_nhds (by positivity : 0 < δ^4/4)),
    hv.eventually (ge_mem_nhds (by positivity : 0 < δ/2))] with n hdq hk hn h1 h2 h3
  refine ⟨hd,hu,h1,h2,?_⟩
  have k : (2:ℝ)^((r.G n).exponent δ)/(r.G n).dP ≤ δ/2 :=
    (r.j n).partitionRate r.hb hd (r.many n) hdq hk hn
  linarith only [h3,k]
end Run

lemma ramp {D : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ n in atTop, D n i) :
    ∃ (offset : ℕ) (f : ℕ → ℕ), Tendsto f atTop atTop ∧ ∀ n, D (n+offset) (f n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h 0)
  let f := fun n => Nat.findGreatest (D (n+k)) n
  refine ⟨k,f,tendsto_atTop.mpr ?_,fun n => Nat.findGreatest_spec (Nat.zero_le _) (hk _ (by omega))⟩
  intro i
  filter_upwards [eventually_ge_atTop i,(tendsto_add_atTop_nat k).eventually (h i)] with n a c
  exact Nat.le_findGreatest a c

def tol (i : ℕ) := (1/((i:ℝ)+1))/64
lemma tol0 (i : ℕ) : 0 < tol i := by unfold tol;positivity
lemma tol64 (i : ℕ) : tol i ≤ 1/64 :=
  div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < i+1)).mpr (by simp)) (by norm_num)
lemma tolLimit : Tendsto tol atTop (𝓝 0) := by
  simpa only [zero_div] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 64
theorem Run.accuracy (r : Run b) :
    ∃ (off : ℕ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ n, Accurate (r.G (n+off)) (gamma b) (δ n) := by
  obtain ⟨off,f,hf,h⟩ := ramp (D := fun n i => Accurate (r.G n) (gamma b) (tol i))
    (fun i => r.fixed (tol0 i) (tol64 i))
  exact ⟨off,tol ∘ f,tolLimit.comp hf,h⟩
end Pick

end RichCircles.Cuts.Arithmetic
end
