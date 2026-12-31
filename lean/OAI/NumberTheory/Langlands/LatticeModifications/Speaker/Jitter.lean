module

public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Speaker

/-! FG ordinary rectangles under a small sensor jitter. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Rates EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

namespace Speaker

def LowJitter (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape} (e e' : Terrain l y)
    (A : Badges) (z : Badge → ℕ) {Z} (P : e.venue.Pose Z) (P' : e'.venue.Pose Z) : Prop :=
  ∀ b ∈ A, let m := zoomMicro (z b)
           ∀ (hb : b.slot ∈ Z) (j : m.Leaf),
             dist ((o.vox.vibe (P.songs e.sched b hb m j)).voltage b.chip).dir
               ((o.vox.vibe (P'.songs e'.sched b hb m j)).voltage b.chip).dir ≤ 1 / m.peak^3

def Fidelity (o : Outpost B) (l : S.Scope o.p) (y : ℕ → S.QuakeShape) : Prop :=
  Amplifies o l y ∧ ∃ D : ℝ,
    ∀ (ε : ℝ) (e e' : Terrain l y) (A : Badges) (z : Badge → ℕ) {Z}
      (P : e.venue.Pose Z) (P' : e'.venue.Pose Z),
      Audible D ε e A z P → Audible D ε e' A z P' →
      LowJitter o e e' A z P P' →
      A.slots ⊆ Z →
      rdist (o.vox.rect e (A.withZoom z) P) (o.vox.rect e' (A.withZoom z) P') ≤
        ε * (A.withZoom z).mass

end Speaker
end OAI.NumberTheory.Langlands.LatticeModifications
