module

public import OAI.NumberTheory.Langlands.RSCompletion
public import OAI.NumberTheory.Langlands.RS.Gamma
public import OAI.NumberTheory.Langlands.AutoFamily.FamilyBasic
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.EulerData.LocalFactor
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Local formulas at finite places for not necessarily tempered families. -/

public section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open Extensions

/-- Small interface to Hilbert/BZ bridge lemmas. -/
class BZBridge : Prop where
  dual {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (π : HilbDual (MGL n K)) :
    π.dual.toIrr = π.toIrr.dual
  conjugate {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (π : HilbDual (MGL n K)) :
    π.toIrr.dual = π.toIrr.conjugate
  unitarizable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (π : HilbDual (MGL n K)) : π.toIrr.rep.Unitarizable

open FiniteRS (PairFactors PairRoots PairSpherical)

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  (π : AutoFamily F n) (τ : AutoFamily F m) (v : FinPlace F)
  [FiniteRS.PairTheory]

local notation "K" => Place.Comp (Place.finite v)
local notation "ψ" => stdCharacter K
local notation "p" => π (Place.finite v)
local notation "t" => τ (Place.finite v)

lemma pairEpsilon_degree (h : ψ ≠ 1) :
    (pairEpsilon p t).HasDegree v.q (π.pairConductor τ v + (ψ).conductor * (n*m : ℕ)) := by
  rw [pairEpsilon_nonarch, ← v.resCard_comp, Nat.cast_mul, ← mul_assoc]
  exact PairFactors.degree h _ _

section

variable [BZBridge]

lemma norm_pairEpsilon_half_finite (h : ψ ≠ 1) : ‖pairEpsilon p t (1/2)‖ = 1 := by
  rw [pairEpsilon_nonarch]
  exact PairFactors.norm_half h (BZBridge.unitarizable _) (BZBridge.unitarizable _)

lemma pair_dual_roots :
    (π.dual.pair τ.dual).roots v = (π.pair τ).bar.roots v := by
  simp only [EulerData.roots_bar, AutoFamily.pair_roots, AutoFamily.dual_apply, BZBridge.dual,
    BZBridge.conjugate, PairRoots.conjugate]

lemma pairConductor_dual :
    π.dual.pairConductor τ.dual v = π.pairConductor τ v := by
  simp only [AutoFamily.pairConductor, AutoFamily.dual_apply, BZBridge.dual,
    PairFactors.conductor_dual]

lemma pairGamma_finite :
    pairGamma p t =
    pairEpsilon p t * ((π.pair τ).bar.localFactor (Place.finite v)).reflect 1 /
      (π.pair τ).localFactor (Place.finite v) := by
  rw [pairGamma_nonarch, pairEpsilon_nonarch]
  simp only [EulerData.localFactor_finite, EulerData.localFinite,
    ← pair_dual_roots, AutoFamily.pair_roots, AutoFamily.dual_apply, BZBridge.dual]
  rw [← v.resCard_comp]
  exact FiniteRS.pairGamma_eq _ _ _

end

variable [Satake.Classify]
  (hp : (π (.finite v)).Spherical) (ht : (τ (.finite v)).Spherical)
include hp ht

lemma pairConductor_spherical : π.pairConductor τ v = 0 :=
  PairSpherical.conductor₂ ((p).spherical_toIrr.mpr hp) ((t).spherical_toIrr.mpr ht)

lemma pair_roots_spherical :
    (π.pair τ).roots v = (p).satake.tensor (t).satake := by
  rw [← hp.satake_toIrr, ← ht.satake_toIrr]
  exact PairSpherical.roots₂ ((p).spherical_toIrr.mpr hp) ((t).spherical_toIrr.mpr ht)

lemma pairEpsilon_spherical (h : ψ ≠ 1) (hd : (ψ).conductor = 0) :
    pairEpsilon p t = 1 := by
  rw [pairEpsilon_nonarch]
  exact PairSpherical.epsilon h hd ((p).spherical_toIrr.mpr hp) ((t).spherical_toIrr.mpr ht)

lemma pairGamma_spherical [BZBridge] (h : ψ ≠ 1) (hd : (ψ).conductor = 0) :
    let A := (p).satake.tensor (t).satake
    pairGamma p t = (MerUnits.ofRoots v.q (A.map conj)).reflect 1 / MerUnits.ofRoots v.q A := by
  rw [pairGamma_finite, pairEpsilon_spherical _ _ _ hp ht h hd, one_mul]
  simp only [EulerData.localFactor_finite, EulerData.localFinite, EulerData.roots_bar,
    pair_roots_spherical _ _ _ hp ht]

end OAI.NumberTheory.Langlands.RS
