module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slip

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open AssayRun OZero PressureRoots Filter

set_option autoImplicit false

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {I : Type}
variable {L : Loupe I} {f : Supply.Face}
variable {T : I → Terrain l y} {t : Terrain l y} {A : Badges}
variable {k : ∀ i, o.Cuts S (L.letters A i)}

local notation "r" => Terrain.land T t L.zoom
local notation "c" => Terrain.cap o T t L.zoom A

theorem Slip.landfall (h : Slip L f T t A k) {σ : Sampler o.vox l y}
    (g : Reader σ) (b) : Landfall L T t A b :=
  ⟨g.anchors h.verdict.valid b, g.stable h.verdict.valid⟩

theorem Slip.shore (h : Slip L f T t A k) {σ : Sampler o.vox l y} (g : Reader σ) (b) :
    HighWater L.frame c (finiteHelm L T t A σ) k ((r).Allows A) (atShore L T t A b) :=
  h.finite σ b g.valid (h.landfall g b)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
