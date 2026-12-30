module
public import QuantDetRows

/-! Extract two square minors for the recovered square. The support is closed
under reversal. Each term in either determinant thus uses both orientations
of every supported pair, including when the distinguished row is masked. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Finset
open scoped Classical
variable {K I : Type*} [Field K] {u : I → J → K}

/-- A single choice of row indices and column support serves both determinants. -/
structure RatioMinors (u : I → J → K) where
  i : I
  j : J
  s : Finset Col
  small : s.card ≤ 30
  reverse : Equiv.Perm s
  rev_eq : ∀ x, (reverse x).val = x.val.swap
  rows : s → I
  A : Matrix s s K
  B : Matrix s s K
  hnA : A.det ≠ 0
  hnB : B.det ≠ 0
  square : (u i j)^2 = A.det / B.det
  entryA : ∀ l p, A l p = 0 ∨ A l p = u (rows l) p.val.1 / u (rows l) p.val.2
  entryB : ∀ l p, B l p = 0 ∨ B l p = u (rows l) p.val.1 / u (rows l) p.val.2

private def sheet (d : J → J → K) : Finset Col := univ.filter fun q => d q.1 q.2 ≠ 0

private lemma mem_sheet {d : J → J → K} (q : Col) :
    q ∈ sheet d ↔ d q.1 q.2 ≠ 0 := by simp [sheet]

private lemma sheet_sum (d e f : J → J → K) (he : ∀ a b, d a b = 0 → e a b = 0) :
    (∑ q : sheet d, e q.val.1 q.val.2 * f q.val.1 q.val.2) =
       ∑ a, ∑ b, e a b * f a b := by
  have hz : ∀ q ∉ sheet d, e q.1 q.2 = 0 :=
    fun q hq => he _ _ (by_contra fun h => hq ((mem_sheet q).mpr h))
  have h := restrictSum (e := fun q => e q.1 q.2) hz (fun q => f q.1 q.2)
  rw [Fintype.sum_prod_type] at h
  exact ((sheet d).sum_subtype (p := fun q => q ∈ sheet d) (fun _ => Iff.rfl)
    (fun q => e q.1 q.2 * f q.1 q.2)).symm.trans h

private lemma sheet_small {d : J → J → K} (m : Minimal u (fun _ => 1) d) :
    (sheet d).card ≤ 30 := by
  have sub : sheet d ⊆ RichCircles.offDiag := by
    intro q hq
    exact mem_filter.mpr ⟨mem_univ _, fun h => ((mem_sheet q).mp hq) (h ▸ m.diag _)⟩
  exact (card_le_card sub).trans (show RichCircles.offDiag.card ≤ 30 by decide)

private def ratioRow (d : J → J → K) (u : I → J → K) (i : I) (p : sheet d) : K :=
  u i p.val.1 / u i p.val.2

private lemma sheet_minimal {d : J → J → K} (m : Minimal u (fun _ => 1) d)
    (c : sheet d) (e : sheet d → K) (he : e c = 0)
    (hrel : ∀ i, ∑ l, e l * ratioRow d u i l = 0) : ∀ l, e l = 0 := by
  let g (a b : J) := if h : (a,b) ∈ sheet d then e ⟨(a,b),h⟩ else 0
  have ge (l : sheet d) : g l.val.1 l.val.2 = e l := dite_eq_left l.property
  have gz : ∀ a b, d a b = 0 → g a b = 0 :=
    fun a b h => dite_eq_right (fun ht => ((mem_sheet _).mp ht) h)
  have hg := m.minimal g gz ⟨c.val.1,c.val.2,(mem_sheet _).mp c.property,(ge c).trans he⟩
  have gr : ∀ i, ∑ a, ∑ b, g a b * rect (u i) (fun _ => 1) a b = 0 := by
    intro i
    rw [← sheet_sum d g _ gz]
    simpa only [ge, rect, div_one, ratioRow] using hrel i
  exact fun l => (ge l).symm.trans (hg gr _ _)

/-- The determinant construction uses a minimal dependence of unnormalized
ratios. No estimate for the height of its coefficients enters the proof. -/
theorem ratio_minors (law : RelationLaw u) (hu : ∀ i j, u i j ≠ 0)
    {d : J → J → K} (m : Minimal u (fun _ => 1) d) : Nonempty (RatioMinors u) := by
  have rel : ∀ i, ∑ a, ∑ b, d a b * (u i a / u i b) = 0 := by
    simpa only [rect, div_one] using m.relation
  obtain ⟨sk,ann⟩ := law d m.diag rel
  obtain ⟨j,k,hjk⟩ := m.nonzero
  have hkj : d k j ≠ 0 := by rw [sk]; exact neg_ne_zero.mpr hjk
  obtain ⟨i,ha⟩ := witnessRow m hjk hkj
  obtain ⟨hb,eq⟩ := recoverSquare d (u i) (fun _ => 1) j (hu i j)
    (fun t => by simpa [coeff] using sk t j) (by simpa [coeff] using ann i j) ha
  let c : sheet d := ⟨(j,k), (mem_sheet _).mpr hjk⟩
  let w (p : sheet d) := d p.val.1 p.val.2
  have pair (f : J → J → K) : (∑ p : sheet d, w p * f p.val.1 p.val.2) =
      ∑ a, ∑ b, d a b * f a b := sheet_sum d d f (fun _ _ h => h)
  have kill (t : I) : ∑ l, w l * ratioRow d u t l = 0 :=
    (pair (fun a b => u t a / u t b)).trans (rel t)
  obtain ⟨M,a,hna,hm,form⟩ := determinant_completion _ c w hjk kill (sheet_minimal m c)
  let f (p : sheet d) := if p.val.1 = j then ratioRow d u i p else 0
  let g (p : sheet d) := if p.val.2 = j then ratioRow d u i p else 0
  have hf : (M.updateRow c f).det = a * outSum d (u i) (fun _ => 1) j := by
    rw [form]
    congr 1
    refine (pair (fun a b => if a = j then u i a / u i b else 0)).trans ?_
    simp [outSum,rect,mul_ite,sum_ite_irrel]
  have hg : (M.updateRow c g).det = a * inSum d (u i) (fun _ => 1) j := by
    rw [form]
    congr 1
    refine (pair (fun a b => if b = j then u i a / u i b else 0)).trans ?_
    simp [inSum,rect,mul_ite]
  let rev (p : sheet d) : sheet d := ⟨p.val.swap, (mem_sheet _).mpr (by
    change d p.val.2 p.val.1 ≠ 0
    rw [sk]
    exact neg_ne_zero.mpr ((mem_sheet _).mp p.property))⟩
  have common (l : sheet d) : ∃ t : I,
      (∀ p, (M.updateRow c f) l p = 0 ∨ (M.updateRow c f) l p = ratioRow d u t p) ∧
      (∀ p, (M.updateRow c g) l p = 0 ∨ (M.updateRow c g) l p = ratioRow d u t p) := by
    by_cases hl : l = c
    · subst l
      refine ⟨i, ?_, ?_⟩ <;> intro p <;> rw [Matrix.updateRow_self]
      · unfold f
        split <;> simp
      · unfold g
        split <;> simp
    · obtain ⟨t, ht⟩ := hm l hl
      exact ⟨t, fun p => Or.inr (by rw [Matrix.updateRow_ne hl,ht]),
        fun p => Or.inr (by rw [Matrix.updateRow_ne hl,ht])⟩
  choose rows hrows using common
  refine ⟨⟨i,j,sheet d,sheet_small m,⟨rev,rev,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,
    rows, M.updateRow c f, M.updateRow c g, ?_,?_,?_,fun l => (hrows l).1,fun l => (hrows l).2⟩⟩
  · rw [hf]
    exact mul_ne_zero hna ha
  · rw [hg]
    exact mul_ne_zero hna hb
  · rw [hf,hg,mul_div_mul_left _ _ hna]
    exact eq

end RichCircles.Quant
end
