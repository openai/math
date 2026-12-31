module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Safe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
public import OAI.NumberTheory.Langlands.LatticeModifications.SamplingBooth
public import OAI.NumberTheory.Langlands.AG.GD.Tile

/-!
# Offers of the ordinary sampler

Curvature credentials via a wave and vertical correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

/-- A vertical fee, as a function of label, frame and vector. -/
abbrev Charge (D : Setting R) (C : Scene S F) (σ : Type) :=
  D.Stone → C.Framed → F.Vec σ → ℝ

/-- Allowed vertical fees. -/
abbrev Tariff (Y : Deck O σ) (D : Setting R) (C : Scene S F) :=
  EPicR Y.special.gd → Charge D C σ → Prop

variable {M : Deck O Empty} (ct : M.Activation r C) (vertical : Tariff M D C)
variable (s : M.special.gd.Pixel) (Z : Set (M.space F.ring)) (L : EPicR s.gd)

/-- Tape via a wave plus fee, curvature at most L. -/
structure Offer (d : D.Stone) (m : ℝ) (v : C.Strings → ℝ) : Prop where
  below : BddBelow (Set.range v)
  via :
    ∃ w α V u, vertical α V ∧ (∃ b > 0, C.Wavy b w u) ∧
    (L - EPicR.pull s.map (M.special.hrz (-S.signed w) + α) ∈ s.gd.weak) ∧
    ∀ f : C.Framed, v f.strings = clip m (u f.strings + ↑(V d f 0))
  located (f : C.Framed) : v f.strings < m → ct.pt d f 0 ∈ Z

def shop : Booth D.plaques C.Strings where
  ball := C.ball
  safe := (World.plain C).Safe ct s
  tape := Offer ct vertical s Z L

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
