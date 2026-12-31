module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Plant.Bloom
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Hot

/-!
# A cofinal-width criterion for one mint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply Filter

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {W : WireSys B.N} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}

namespace Plant
variable [VelocityKit.{0}]

/-- All eligible point tests at this width and yaw. -/
def Grows (p : Plant o l W y) (D : Daylight S) (a : ℚ) (x : Col → ℚ) : Prop :=
  ∀ {I : Type} (U : UFrame I) (A : Badges) (z : I → Badge → ℕ),
    Nest U A z → Hot U A z → A.face = p.f → A.width = x →
    p.Live D a A → p.Bloom a U A z

/-- Point credentials only on positive-width words at cofinal widths;
no uniformity in yaw required. -/
def Sprout (p : Plant o l W y) (D : Daylight S) : Prop :=
  ∀ a : ℚ, 0 < a → ∀ x₀ : Col → ℚ, ∃ x,
    p.f.supports x ∧ (∀ i ∈ p.f, x₀ i < x i) ∧ p.Grows D a x

/-- Change palette colors away from the job. -/
structure Edit (p : Plant o l W y) where
  colors : Col → S.clock.Color
  side : Col → Bool
  colors_eq (i) : i ∈ p.f → colors i = p.t.colors i
  side_eq (i) : i ∈ p.f → side i = p.t.side i

abbrev Edit.plant {p : Plant o l W y} (v : p.Edit) : Plant o l W y :=
  { p with t := { p.t with colors := v.colors, side := v.side } }

end Plant
end OAI.NumberTheory.Langlands.LatticeModifications.Calla
