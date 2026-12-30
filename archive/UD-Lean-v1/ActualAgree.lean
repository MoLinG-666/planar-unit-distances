module
public import ActualDensity

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
open Edge
def slack (γ : ℝ) := 1-((1:ℝ)/2)^γ
lemma slack0 {γ : ℝ} (hg : 0 < γ) : 0 < slack γ :=
  sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hg)
def normal (γ : ℝ) := (2:ℝ)^γ + 1
structure Large (H γ : ℝ) : Prop where
  H32 : 32 ≤ H
  H8 : 8/slack γ ≤ H
  tiny : (2/H)^γ ≤ (1:ℝ)/32
lemma existsLarge {γ : ℝ} (hg : 0 < γ) : ∃ H, Large H γ := by
  let x := ((1:ℝ)/32)^(1/γ)
  have hx : 0 < x := by unfold x;positivity
  let H := max 32 (max (8/slack γ) (2/x))
  have h : 32 ≤ H := le_max_left _ _
  have ht : 2/x ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨H,h,le_trans (le_max_left _ _) (le_max_right _ _),?_⟩
  have hp : 0 < H := by linarith
  have he : 2/H ≤ x := (div_le_iff₀ hp).mpr (by rw [mul_comm];exact (div_le_iff₀ hx).mp ht)
  apply (Real.rpow_le_rpow (by positivity) he hg.le).trans_eq
  unfold x
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/32),div_mul_cancel₀ _ hg.ne',Real.rpow_one]

variable {a c γ H : ℝ}
namespace Maximal
variable (h : Maximal G.edge a c γ)
include h
lemma halfCross (hl : Large H γ) (hd : 1/G.dQ ≤ slack γ/4) (U : P → Prop) (V : Q → Prop)
    (hs : a*num U+c*num V ≤ 1/2) :
    mass G U V ≤ (H/2)*cross G U V := by
  have h0 := slack0 h.hg
  have hm := mpos G U V
  have hd' := mul_le_mul_of_nonneg_right hd hm
  have hf := mul_le_mul_of_nonneg_left (cpos G U V) h0.le
  have b : slack γ * mass G U V ≤ 4*cross G U V := by
    unfold slack at *
    rw [crossEq] at hf ⊢
    linarith only [hf,hd',h.high U V hs]
  have k := mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).mp hl.H8) (cpos G U V)
  apply le_of_mul_le_mul_left _ h0
  linarith only [b,k]

theorem expand (hl : Large p.H γ) (hd : 1/G.dQ ≤ min (1/32) (slack γ/4))
    (he : p.η = modulus (normal γ) γ (1/G.dQ) (2*p.H*p.τ)) : Expansion G p := by
  obtain ⟨hd,hq⟩ := le_min_iff.mp hd
  have hp : 0 < p.H := by linarith only [hl.H32]
  constructor
  · intro U V u
    have s : mass G U V ≤ 1/p.H := (le_div_iff₀ hp).mpr (by rw [mul_comm];exact u.le)
    have e := h.smallBox hd U V s
    rw [←mul_div_assoc,mul_one] at e
    have hh := mul_le_mul_of_nonneg_right (add_le_add hl.tiny hd) (mpos G U V)
    linarith only [e,hh]
  · intro U V
    rcases le_total (a*num U+c*num V) (1/2) with k|k
    · exact (min_le_left _ _).trans (h.halfCross hl hq U V k)
    have s : a*num (Pick.neg U)+c*num (Pick.neg V) ≤ 1/2 := by
      rw [numNeg,numNeg];linarith only [h.norm,k]
    have e := h.halfCross hl hq _ _ s
    have em : mass G (Pick.neg U) (Pick.neg V) = 2-mass G U V := compl G U V
    have ec : cross G (Pick.neg U) (Pick.neg V) = cross G U V := by
      rw [crossEq,invert,em,crossEq];ring
    rw [ec,em] at e
    exact (min_le_right _ _).trans e
  · intro U V s
    have k := (mpos G U V).trans s
    rw [he,modulus,normal]
    apply (h.smallBox hd U V s).trans
    apply mul_le_mul_of_nonneg_right _ (mpos G U V)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) k]
    have u : 0 ≤ (2:ℝ)^γ * (1/G.dQ) := by have := G.posQ;positivity
    linarith only [u,Real.rpow_nonneg k γ]
end Maximal
end Pick

end RichCircles.Cuts.Arithmetic
end
