module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.HasCoefficient
public import OAI.NumberTheory.Langlands.Param.Composite

/-! P6 fun:main; stronger inputs scope, all continuous reps and allowing rank zero. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open Param

namespace Isobar

variable {J : Type} {n : J → ℕ} (r : FRep ℂ (PiGL n)) (I : J → Isobar F)

structure IsTransfer (T : Isobar F) : Prop where
  finite (v) : IsComposite r (fun j ↦ (I j).params.finite v) (T.params.finite v)
  infinite (v) : IsComposite r (fun j ↦ (I j).params.infinite v) (T.params.infinite v)

/-- Isobar transfer, totalized. -/
def transfer : Isobar F := Classical.epsilon (IsTransfer r I)

end Isobar

namespace Fun

open Isobar

/-- Existence and uniqueness with parameters at every place. -/
def Main : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {J : Type} {n : J → ℕ} (r : FRep ℂ (PiGL n)) (I : J → Isobar F),
    r.IsContinuous → (∀ j, (I j).rank = n j) →
    (transfer r I).rank = r.dim ∧
    ∀ T, IsTransfer r I T ↔ T = transfer r I

/-- Coefficient formula and multiplicities. By `IsComposite.any`, this
works with any bases for computing the composite. -/
def MainCoeff [HasCoeff K] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {J : Type} {n : J → ℕ} (r : FRep ℂ (PiGL n)) (I : J → Isobar F),
    r.IsContinuous → (∀ j, (I j).rank = n j) →
    ∃ V, IsComposite r (fun j ↦ (I j).globalParam K ι) V ∧
      (transfer r I).HasCoefficient V

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
