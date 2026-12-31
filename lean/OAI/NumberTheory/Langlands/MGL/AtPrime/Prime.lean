module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.AbovePrime
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The marking group at a rational prime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

variable (n : ℕ) (F : Type) [Field F] [NumberField F] (p : Nat.Primes)

namespace MGL

abbrev AtPrime := (v : AbovePrime F p) → MGL n v.1.Comp

namespace AtPrime

def maxK : Subgroup (AtPrime n F p) :=
  Subgroup.pi Set.univ (fun _ ↦ MGL.maxK n _)

def haar : Measure (AtPrime n F p) :=
  Measure.pi (fun _ ↦ MGL.localHaar n _)

variable {n F p}

def detAmp : AtPrime n F p →* ℝ where
  toFun g := ∏ v, MGL.detNorm (g v)
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

end AtPrime
end MGL
end OAI.NumberTheory.Langlands
