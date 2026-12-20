module
public import OAI.NumberTheory.ShaFiniteness.Green.Amb
public import OAI.NumberTheory.RankCircuits.Place
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Absolute finite places in the ambient-field convention
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits

/-- A choice of isomorphism at p. -/
abbrev Pad (p : Nat.Primes) := ℂ ≃+* Cp p

variable {p : Nat.Primes}

def padRes (K : Amb) (e : Pad p) : FinEmb K p :=
  e.toRingHom.comp K.val.toRingHom

def padMap (e : Pad p) : ℚ_[p.val] →ₐ[ℚ] ℂ :=
  (e.symm.toRingHom.comp (algebraMap _ _)).toRatAlgHom

/-- Copy of ℚp. Thus `K ⊔ padQ e` is the local field at e. -/
def padQ (e : Pad p) : Amb :=
  (padMap e).fieldRange

variable {K : Type} [Field K] [NumberField K]

open NumberField Real

/-- Contact of two embeddings on local integers, in log units. Zero on the diagonal. -/
def padContact (v w : FinEmb K p) : ℝ :=
  -log (⨆ x : 𝓞 K, ‖v x - w x‖)

/-- Log different at an embedding. -/
def localDiffAt (v : FinEmb K p) : ℝ :=
  ∑ᶠ w, padContact v w

def localDiff (K : Amb) [NumberField K] (e : Pad p) : ℝ :=
  localDiffAt (padRes K e)

end OAI.NumberTheory.ShaFiniteness
