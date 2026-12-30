module
public import EndRectangle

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

def plane (φ : M.K →+* ℂ) : Split.Plane G where
  z := φ ∘ M.layout.z
  w := φ ∘ M.layout.w
  u := φ ∘ M.layout.u
  v := φ ∘ M.layout.b
  iz := φ.injective.comp M.layout.injP
  iu := φ.injective.comp M.layout.injQ
  eq x q h := by
    simp only [Function.comp_apply,←map_sub,←map_mul,M.layout.reciprocal x q h,
      mul_inv_cancel₀ (M.layout.nz x q h),map_one]

structure Space (G : Graph P Q) : Prop where
  hd : 4112 ≤ G.dQ
  hp : 2048 ≤ G.dP
  room : ∃ D : ℝ, 1 ≤ D ∧ (Fintype.card P:ℝ) ≤ G.dP/16*D ∧ 6*D^Split.depth ≤ G.dP/8

theorem noGraph {ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) (acc : 16*sixAnchorConstant*ε ≤ 1)
    (room : Space G) (big : 8*sixAnchorConstant < M.S) (sz : 2*p.H ≤ ε*M.S/16)
    (f : M.F / M.S ≤ p.τ^2)
    (r : rate p.H (zRate p.H p.η p.τ (1/M.S)) (1/M.S) (loss G) ≤ ε/64)
    (l : Expansion G p) (a : Scale p) : False := by
  have s : 0 < M.S := by linarith only [big,sixAnchorConstant_pos]
  let φ : M.K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace M.K)).embedding
  let T := plane M φ
  obtain ⟨D,hd,bd,bg⟩ := room.room
  obtain ⟨A,b,ib,det,mark⟩ := Split.extract G (good M a l ε) T
    (fun _ _ h => h.1) room.hd room.hp (mostly M a l s e f r) hd bd bg
  have ex (i : A) (j : J) : ∃ z, Entry M a l i.val (b j) z ε :=
    entry M a l (mark _ i.property j) sz s e1
  choose u h using ex
  have ch : Split.ChordData φ u (fun i : A => T.atP i) (fun j => T.atP (b j)) := by
    intro i j
    have t := congrArg φ (h i j).chord
    simp only [map_add,map_inv₀,map_ofNat,map_mul,map_sub] at t
    exact t
  exact Split.noLargeRotations (b:=fun j => T.atP (b j)) (T.iz.comp ib) det ch (fun i j => (h i j).nz)
    (fun i r _ j k _ => rectangle M a l (h i j) (h r k) (h i k) (h r j))
    (fun i j => (h i j).big) big acc

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
