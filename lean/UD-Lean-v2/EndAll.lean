module
public import EndTheorem

@[expose] public section
namespace RichCircles
open scoped Classical

/-- All centres in the complex plane, including centres outside the point set. -/
theorem allRichCentres (b : ℝ) (hb : 2 < b) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (P : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
        {q : ℂ | Rich P k q}.Finite ∧
        ({q : ℂ | Rich P k q}.ncard : ℝ) ≤ C * (P.card : ℝ)^2 / (k : ℝ)^b := by
  obtain ⟨C,δ,hC,hδ,H⟩ := richCircleBound b hb
  refine ⟨C,δ,hC,hδ,?_⟩
  intro P k hk hr
  let S := {q : ℂ | Rich P k q}
  have k0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have bound (Q : Finset ℂ) (h : (Q : Set ℂ) ⊆ S) :
      (Q.card : ℝ) ≤ C * (P.card : ℝ)^2 / (k : ℝ)^b :=
    (le_div_iff₀ (Real.rpow_pos_of_pos k0 _)).mpr (H P Q k hk hr (fun _ hq => h hq))
  have fin : S.Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (C * (P.card : ℝ)^2 / (k : ℝ)^b)
    obtain ⟨Q,hQ,rfl⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn.not_ge (bound Q hQ)
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card S fin]
  exact bound fin.toFinset (fun _ h => fin.mem_toFinset.mp h)

end RichCircles
