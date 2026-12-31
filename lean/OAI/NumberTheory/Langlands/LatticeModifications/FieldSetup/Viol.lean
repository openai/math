module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms
public import OAI.ArithmeticGeometry.Langlands.CpUnram.CpFrame

/-!
# Splitter magazines

For short pulse realization (P4). Split-field bases, picked
stepwise, integral at the place of the scope.

See also the earlier P5 variant `Batten` for integral bases per
component.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]

/-- Exposures on a short interval. -/
structure Viol (S : FieldSetup F) (ι : Type) [Fintype ι] [DecidableEq ι] where
  Λ : Period ι
  lo : ℝ
  hi : ℝ
  basis : ℝ → GL ι S.E
  power : ℝ → ι → ℕ

namespace Viol

open ArithmeticGeometry.Langlands

open Matrix
local notation "mg" => GeneralLinearGroup.map

variable {S : FieldSetup F} {ι : Type} [Fintype ι] [DecidableEq ι] (v : S.Viol ι)

/-- Stepwise. -/
def Step : Prop :=
  StepOn v.basis (Set.Ioc v.lo v.hi) ∧ StepOn v.power (Set.Ioc v.lo v.hi)

variable {p : Nat.Primes}

def coeffMap (e : S.E →+* CpUnram p) : S.E →+* FrameC p :=
  (CpUnram.toFrame p).toRingHom.comp e

def frame (e : S.E →+* CpUnram p) (u : ℝ) : Fr p ι :=
  if u ∈ Set.Ioc v.lo v.hi then
    mg (coeffMap e) (v.basis u) *
      gdiag (fun i => (Coil.beta p).z ^ v.power u i)
  else 1

def traj (e : S.E →+* CpUnram p) : Traj p ι where
  Λ := v.Λ
  M u :=
    let k := after p v.lo u
    Coil.twist p k (v.frame e (u + k * Digit.logP p))

/-- The magazine applies to this trajectory. -/
structure Reads (l : S.Scope p) (t : Traj p ι) : Prop where
  span : v.hi ≤ v.lo + Digit.logP p
  integral : Period.lat (v.Λ.fin p) = Period.lat 1
  basis : ∀ u, u ∈ Set.Ioc v.lo v.hi → Same (mg (algebraMap _ l.v.val.Comp) (v.basis u)) 1
  full : ∃ e, l.Compatible e ∧ (v.traj e).Fully t 1

end Viol
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
