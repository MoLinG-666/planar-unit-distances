module
public import QuantSamplePairs
public import Mathlib.Data.Finset.Sym
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Ordinary unordered pairs, including a proof that the incidence sum
counts each exactly twice. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open scoped Classical
open Finset

def unitPair : Sym2 ℂ → Prop :=
  Sym2.lift ⟨fun x y => dist x y = 1, by intro x y; dsimp; rw [dist_comm]⟩

def unitCount (P : Finset ℂ) : ℕ := (P.sym2.filter unitPair).card

def incSum (P : Finset ℂ) : ℝ := ∑ q ∈ P, count P q

theorem double_count (P : Finset ℂ) : incSum P = 2 * (unitCount P : ℝ) := by
  let E := (P ×ˢ P).filter (fun p => dist p.2 p.1 = 1)
  let f := fun p : ℂ × ℂ => s(p.1,p.2)
  have im : E.image f = P.sym2.filter unitPair := by
    rw [Finset.sym2_eq_image]
    ext t
    simp only [E, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,⟨hab,h⟩,rfl⟩
      exact ⟨⟨(a,b),hab,rfl⟩, (dist_comm a b).trans h⟩
    · rintro ⟨⟨⟨a,b⟩,hab,rfl⟩,h⟩
      exact ⟨(a,b),⟨hab, (dist_comm b a).trans h⟩,rfl⟩
  have two (t : Sym2 ℂ) (ht : t ∈ E.image f) :
      (E.filter (fun p => f p = t)).card = 2 := by
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp ht
    obtain ⟨hab,h⟩ := mem_filter.mp he
    change dist b a = 1 at h
    have ne : a ≠ b := by rintro rfl; simp at h
    have hs : (b,a) ∈ E := mem_filter.mpr ⟨by simpa [mem_product,and_comm] using hab, (dist_comm a b).trans h⟩
    have eq : E.filter (fun p => f p = f (a,b)) = {(a,b),(b,a)} := by
      ext p
      have hiff : f p = f (a,b) ↔ p = (a,b) ∨ p = (b,a) := Sym2.mk_eq_mk_iff (p:=p) (q:=(a,b))
      rw [mem_filter, hiff, mem_insert, mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl|rfl)
        · exact ⟨he,Or.inl rfl⟩
        · exact ⟨hs,Or.inr rfl⟩
    rw [eq]
    simp [ne]
  have Ecount : E.card = 2 * unitCount P := by
    calc
      E.card = ∑ t ∈ E.image f, (E.filter (fun p => f p = t)).card :=
        card_eq_sum_card_image _ _
      _ = ∑ _ ∈ E.image f, 2 := sum_congr rfl two
      _ = _ := by simp [im,unitCount,Nat.mul_comm]
  have hE : E.card = ∑ q ∈ P, (P.filter fun p => dist p q = 1).card := by
    simp only [E,Finset.card_filter,Finset.sum_product]
  rw [hE] at Ecount
  unfold incSum count
  exact_mod_cast Ecount

theorem crude (P : Finset ℂ) : incSum P ≤ (P.card:ℝ)^2 := by
  calc
    _ ≤ ∑ _ ∈ P, (P.card:ℝ) := by
      apply sum_le_sum
      intro x _
      exact Nat.cast_le.mpr (card_filter_le _ _)
    _ = _ := by simp [sq]
end RichCircles.Quant
end
