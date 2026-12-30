module

public import RichCircles.WalkGroups

/-! The signed two-path identity for a fixed partition. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk

lemma Law.absE {X : Type*} (p : Law X) (f : X → ℝ) :
    |p.E f| ≤ p.E (fun x => |f x|) := by
  rw [abs_le]
  refine ⟨?_,p.mono fun x => le_abs_self _⟩
  have h := p.mono (f := fun x => (-1) * |f x|) (g := f)
    (fun x => by simpa only [neg_one_mul] using neg_abs_le (f x))
  rw [p.scale,neg_one_mul] at h
  exact h

def signed (x y z : ℝ) := x*z - (1/2)*(x*y+y*z)
namespace Graph
variable {P Q L : Type*} [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)

def paths (π : Partition Q) (f : P → L) (b : Q → L) (D : L → L → L → ℝ) :=
  G.inc.E fun e => (1/2) * ((G.points e.2).E (fun x => D (f e.1) (b e.2) (f x)) +
                            (G.group π e).E (fun q => D (b e.2) (f e.1) (b q)))

def n (π : Partition Q) (b : Q → ℝ) (e : P × Q) := (G.group π e).E b

theorem signedIdentity (π : Partition Q) (g : P → ℝ) (b : Q → ℝ) (hb : ∀ q, |b q| ≤ 1) :
    G.paths π g b signed - (1/2)*G.inc.E (fun e => (G.m g e.2 - G.n π b e)^2) =
    G.inc.E (fun e => π.residual G.κ (G.m g) e.2 * (G.n π b e - b e.2)) := by
  let M := G.m g
  let N := G.n π b
  let u := π.mean G.κ M
  let A (e : P × Q) := M e.2 * (g e.1 - M e.2)
  let B (e : P × Q) := N e * (b e.2 - N e)
  let C (e : P × Q) := b e.2 * (g e.1 - M e.2)
  let D (e : P × Q) := g e.1 * (b e.2 - N e)
  let H (e : P × Q) := u (π.tag e.2) * (b e.2 - N e)
  have ha : G.inc.E A = 0 := G.centerZero g M
  have hc : G.inc.E C = 0 := G.centerZero g b
  have hb' : G.inc.E B = 0 := G.groupZero π b hb fun x a => (π.draw (G.centers x) a).E b
  have hd : G.inc.E D = 0 := G.groupZero π b hb fun x _ => g x
  have hh : G.inc.E H = 0 := G.groupZero π b hb fun _ a => u a
  rw [← sub_eq_zero]
  calc
    _ = G.inc.E (fun e => (1/2)*A e + (1/2)*B e - (3/4)*C e + (1/4)*D e - H e) := by
      rw [paths,← G.inc.scale,← G.inc.sub,← G.inc.sub]
      apply G.inc.congr
      intro e
      simp only [signed,Law.sub,Law.add,Law.scale,Law.const,A,B,C,D,H,M,N,u,Partition.residual,m,n]
      ring
    _ = 0 := by
      simp only [Law.add,Law.sub,Law.scale,ha,hb',hc,hd,hh,mul_zero,add_zero,sub_zero]

theorem signedEstimate {δ : ℝ} {π : Partition Q} (good : G.Good δ π)
    (g : P → ℝ) (b : Q → ℝ) (hg : ∀ x, |g x| ≤ 1) (hb : ∀ q, |b q| ≤ 1) :
    |G.paths π g b signed - (1/2)*G.inc.E (fun e => (G.m g e.2 - G.n π b e)^2)| ≤ 4*δ := by
  rw [G.signedIdentity π g b hb]
  apply le_trans (G.inc.absE _)
  calc
    _ ≤ G.inc.E (fun e => |π.residual G.κ (G.m g) e.2| * 2) := by
      apply G.inc.mono
      intro e
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hn : |G.n π b e| ≤ 1 := (G.group π e).absBound hb
      exact (abs_sub _ _).trans (by linarith [hb e.2])
    _ = π.error G.κ (G.m g) * 2 := by
      rw [G.inc.right,G.byCenter]
      simp only [Law.const,Partition.error]
    _ ≤ 4*δ := by linarith [good g hg]

end Graph
end RichCircles.Walk
end
