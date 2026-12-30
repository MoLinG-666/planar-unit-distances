module
public import ActualBand

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open NumberField Mesh
open Real (exp log)
def room (M : ℝ) := 8*M + log 800 + 1

lemma levelFloor {T Ω : Type} [Fintype T] [MeasurableSpace Ω]
    (μ : Measure Ω) (a : Ω → T) (g : T → ℝ) (b : ℝ)
    (hu : ((GridPatterns.law μ a).push Subtype.val).total = 1)
    (h : ∀ ω, b ≤ g (a ω)) : b ≤ ((GridPatterns.law μ a).push Subtype.val).E g := by
  rw [Mass.push_total] at hu
  rw [Mass.push_E]
  have k := (GridPatterns.law μ a).mono (f := fun _ => b) (g := fun j => g j.val) (by
    rintro ⟨_,ω,rfl⟩
    exact h ω)
  rwa [Mass.const,hu,mul_one] at k

lemma minPattern {V : Type} [Fintype V] [Field K] [NumberField K] (v : InfinitePlace K) (z : V → K)
    (g : PartitionBits V → ℝ) (t : ℝ) :
    ∃ r, Fine (v.embedding ∘ z) t r ∧
      ∀ s, t + log 800 ≤ s → s ≤ t + log 800 + 1 →
      g r ≤ (patterns (.inl v) z s).E g := by
  let A := univ.filter (Fine (v.embedding ∘ z) t)
  have hn : A.Nonempty := by
    exact ⟨encoded (v.embedding ∘ z) (t+log 800) 0,mem_filter.mpr
      ⟨mem_univ _,Mesh.fine _ le_rfl (le_add_of_nonneg_right zero_le_one) _⟩⟩
  obtain ⟨i,hi,he⟩ := exists_min_image A g hn
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  intro s l u
  rw [patterns]
  refine levelFloor Squares.frames (encoded (v.embedding ∘ z) s) g _ ?_ ?_
  · exact patterns_one (.inl v) z s
  · intro ω
    exact he _ (mem_filter.mpr ⟨mem_univ _,Mesh.fine _ l u ω⟩)

lemma integrate_floor {A L R k : ℝ} {f : ℝ → ℝ} (a : ℝ → ℝ)
    (hi : Integrable f) (hn : ∀ s, 0 ≤ f s)
    (eq : ∀ s, L ≤ s → s < R → f s = a s)
    (h : ∀ s, A ≤ s → s ≤ A+1 → (L ≤ s ∧ s ≤ R) ∧ k ≤ a s) :
    k ≤ ∫ s, f s := by
  have hk : (∫ s, k * segment A (A+1) s) = k := by
    rw [integral_const_mul,segLen _ _ (by linarith)];ring
  apply hk.ge.trans
  apply integral_mono_ae ((segInt _ _).const_mul _) hi
  filter_upwards [avoid R] with s hs
  by_cases hb : s ∈ Set.Icc A (A+1)
  · obtain ⟨⟨l,r⟩,u⟩ := h s hb.1 hb.2
    rw [segIn hb.1 hb.2,mul_one,eq s l (lt_of_le_of_ne r hs)];exact u
  · rw [segment,Set.indicator_of_notMem hb,mul_zero];exact hn s

namespace Stage
variable (m : Stage) (v : InfinitePlace m.K)
def med := ((m.layout.sampler m.part).core m.scale (.inl v)).m
def localSite := m.input.sys.atV (.inl v)

lemma rowEq (s : ℝ) (h : (m.localSite v).p.L ≤ s) (k : s < (m.localSite v).p.R) :
    (m.localSite v).gapR s = m.layout.rowGap m.part (.inl v) s :=
  Set.indicator_of_mem (show s ∈ Set.Ico (m.localSite v).p.L (m.localSite v).p.R from ⟨h,k⟩) _
lemma colEq (s : ℝ) (h : (m.localSite v).p.L ≤ s) (k : s < (m.localSite v).p.R) :
    (m.localSite v).gapC s = m.layout.colGap m.part (.inl v) s :=
  Set.indicator_of_mem (show s ∈ Set.Ico (m.localSite v).p.L (m.localSite v).p.R from ⟨h,k⟩) _

lemma chooseBands {M : ℝ} (hm : 0 < M) (hp : room M ≤ log (1/m.par.τ)) :
    ∃ r c, m.layout.ChartsAt v (m.med v) M r c ∧
      gap m.G m.part r + gap m.G m.part c ≤ (m.localSite v).energy := by
  let t := m.med v+8*M
  obtain ⟨r,fr,hr⟩ := minPattern v m.layout.Z (gap m.G m.part) t
  obtain ⟨c,fc,hc⟩ := minPattern v m.layout.U (gap m.G m.part) (-t)
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 800)
  unfold room at hp
  refine ⟨r,c,⟨fr,fc⟩,add_le_add ?_ ?_⟩
  · apply integrate_floor (A := t+log 800) _ (m.localSite v).ri (m.localSite v).r0 (m.rowEq v)
    intro s a b
    refine ⟨m.band_room v s ?_,hr s a b⟩
    change |s-m.med v| ≤ _
    unfold t at *
    rw [abs_le]; constructor <;> linarith only [a,b,hm,hl,hp]
  · apply integrate_floor (A := -(-t+log 800+1)) _ (m.localSite v).ci (m.localSite v).c0 (m.colEq v)
    intro s a b
    refine ⟨m.band_room v s ?_,hc (-s) (by linarith only [a,b]) (by linarith only [a,b])⟩
    change |s-m.med v| ≤ _
    unfold t at *
    rw [abs_le]; constructor <;> linarith only [a,b,hm,hl,hp]
end Stage

end RichCircles.Cuts.Arithmetic
end
