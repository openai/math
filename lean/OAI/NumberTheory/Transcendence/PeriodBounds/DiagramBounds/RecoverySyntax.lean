module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.LayoutAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Recentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BandLayout

/-! Seeds to approximate via recovery. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

def blaze (u v : ℝ) : ResidueForm := .perm (.tensor (.tile u) (.tile v))

/-- Syntax of recovery. -/
def Recipe.torch (color : ℕ) (t : unitInterval) (u v : ℝ) : Recipe :=
  ⟨.blend t (.shot color (blaze u v))
    (.known .one (.tensor (.tile 0) (blaze (u / t) (v / t)))), blaze u v, .one⟩

variable [Digit] {B : Type}

abbrev panel (I : Type) (r : Region) := I × Bool → Word r

def beam (I : Type) [Finite I] (r : Region) (u v : ℝ) : SeedExpr (panel I r) :=
  .perm (duetRack I r).partition.symm (.tensor (.tile _ u) (.tile _ v))

namespace Seating.Plan

variable [Finite B] (I : B → Type) [∀ b, Finite (I b)]
  {R : B → ℕ → Type} {N : ℕ} (p : Plan R N)

def serial (z : B × Fin N) : ℕ := Finite.equivFin _ z

omit [Digit] in
lemma serial_injective : Function.Injective (serial (B := B) (N := N)) :=
  Fin.val_injective.comp (Finite.equivFin _).injective

abbrev M (z : B × Fin N) := panel (I z.1) (p.bin z).r

abbrev inputsOf : SeedTable where
  Tag := B × Fin N
  M := p.M I
  E := p.M I
  color := serial

abbrev wick (z : B × Fin N) (u v : ℝ) : SeedExpr (p.M I z) :=
  beam _ _ u v

def torch (z : B × Fin N) (t : unitInterval) (u v : ℝ) :
    SeedPreparation (p.inputsOf I) (p.M I z) :=
  ⟨_, p.wick I z u v, .one,
    .blend t (SeedTree.shot (P := p.inputsOf I) z (p.wick I z u v))
      (.known _ (.tensor (.tile _ 0) (p.wick I z (u/t) (v/t))))⟩

lemma recipe_torch (z : B × Fin N) (t : unitInterval) (u v : ℝ) :
    (p.torch I z t u v).recipe = .torch (serial z) t u v := rfl

variable {A : Arena}

abbrev light (z : B × Fin N) (song : BlockStates I R A) : A (p.M I z) :=
  song _ _ (p.bin z).g

end Seating.Plan
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
