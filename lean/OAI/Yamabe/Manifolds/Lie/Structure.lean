module

public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace OAI

/-!
# Exponential coordinates for smooth groups
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

/-- Data needed to construct a Lie group: smooth group, single leaf, with
a smooth exponential from the chosen Banach space `Lie`, respecting scalar
addition along lines, and a smooth (local at the identity) inverse. -/
structure LieData (G : Type u) [Group G] [TopologicalSpace G] [Space G]
    extends SmoothGroup G, Unparameterized G where
  Lie : Type u
  [lieNorm : NormedAddCommGroup Lie]
  [lieSpace : NormedSpace ℝ Lie]
  [lieComplete : CompleteSpace Lie]
  exp : Lie → G
  log : G → Lie
  smooth_exp : Smooth ⊤ exp
  smoothAt_log : SmoothAt ⊤ log 1
  log_exp_eventually : ∀ᶠ x in 𝓝 0, log (exp x) = x
  exp_log_eventually : ∀ᶠ g in 𝓝 1, exp (log g) = g
  exp_add_smul (s t : ℝ) (x : Lie) : exp ((s + t) • x) = exp (s • x) * exp (t • x)

attribute [instance] LieData.lieNorm LieData.lieSpace LieData.lieComplete

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]

/-- Technical data: `{x | mark x = x}` indicates a chosen log domain (for
the `Model` class), respecting products definitionally. -/
structure LieData.ValidChartDomain (d : LieData G) (mark : G → G) : Prop where
  one : mark 1 = 1
  isOpen : IsOpen {x | mark x = x}
  smoothAt_log {x} (hx : mark x = x) : SmoothAt ⊤ d.log x
  exp_log {x} (hx : mark x = x) : d.exp (d.log x) = x
  log_exp_eventually {x} (hx : mark x = x) : ∀ᶠ y in 𝓝 (d.log x), d.log (d.exp y) = y

/-- Lie group structure (real, possibly infinite dimensional).
Construct with `LieGroup.of` from data in `LieData`. -/
class LieGroup (G : Type*) [outParam (Group G)] [outParam (TopologicalSpace G)]
    [outParam (Space G)] where
  data : LieData G
  mark : G → G
  valid_domain : data.ValidChartDomain mark
attribute [reducible] LieGroup.data
attribute [implicit_reducible] LieGroup.mark

variable (G) [LieGroup G]

instance (priority := 100) : SmoothGroup G := LieGroup.data.toSmoothGroup
instance (priority := 100) : Unparameterized G := LieGroup.data.toUnparameterized

/-- Lie algebra; also the tangent model space. -/
abbrev Lie : Type _ := (LieGroup.data (G := G)).Lie

namespace Lie

/-- Lie exponential. -/
@[implicit_reducible]
def exp : Lie G → G := LieGroup.data.exp

/-- Lie logarithm (used locally near `1`). -/
@[implicit_reducible]
def log : G → Lie G := LieGroup.data.log

theorem smooth_exp : Smooth ⊤ (exp G) := LieGroup.data.smooth_exp

theorem smoothAt_log : SmoothAt ⊤ (log G) 1 := LieGroup.data.smoothAt_log

theorem log_exp_ee : ∀ᶠ x in 𝓝 0, log G (exp G x) = x := LieGroup.data.log_exp_eventually

theorem exp_log_ee : ∀ᶠ g in 𝓝 1, exp G (log G g) = g := LieGroup.data.exp_log_eventually

theorem exp_add_smul (s t : ℝ) (x : Lie G) :
    exp G ((s + t) • x) = exp G (s • x) * exp G (t • x) :=
  LieGroup.data.exp_add_smul s t x

end Lie

variable {G} {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

/-- Differential of a smooth homomorphism. -/
def SmoothGroupHom.dLie (f : G →G H) : Lie G →L[ℝ] Lie H :=
  fderiv ℝ (fun x ↦ Lie.log H (f (Lie.exp G x))) 0

end Yamabe.Manifolds

end

end

end OAI
