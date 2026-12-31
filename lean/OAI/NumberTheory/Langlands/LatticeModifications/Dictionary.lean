module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

/-!
# Dictionary: Witt coordinates and local components

At a good rational prime, one completion of F per Frobenius-orbit of embeddings.
The embedding into the Witt constants intertwines the rational gauge convention
with ordinary local fields. This API includes no archimedean data, no trajectory
calibration and no Haar measure comparisons; just the group identification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

namespace FieldSetup.Scope

open ArithmeticGeometry.Langlands

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

open Classical in
/-- Lift a tuple of local elements to a rational gauge. -/
def rise : AtPrime S.n F p →* l.J :=
  if h : ∃ f, l.Match f then h.choose.symm.toMulEquiv.toMonoidHom
  else 1

/-- Arithmetic identification at the donor. -/
structure Dictionary where
  continuous_localize : Continuous l.localize
  continuous_rise : Continuous l.rise
  localize_rise (g) : l.localize (l.rise g) = g
  rise_localize (j) : l.rise (l.localize j) = j
  localize_mem (j) :
    l.localize j ∈ AtPrime.maxK S.n F p ↔ j ∈ J.unit _ _ _ _
  emb (σ : S.Emb) : (l.above σ).1.Comp →ₐ[ℚ_[p.val]] CpUnram p
  isometry_emb (σ : S.Emb) : Isometry (emb σ)
  theta_emb (σ : S.Emb) (x : F) :
    CpUnram.theta p (emb σ (algebraMap _ _ x)) =
      algebraMap (QpBar p) _ (l.τ (σ x))
  map_localize (σ : S.Emb) (j) :
    GeneralLinearGroup.map (emb σ).toRingHom (l.localize j (l.above σ)) =
      J.gauge j σ
  isUnif (v : AbovePrime F p) : IsUnif (p.val : v.1.Comp)
  card (σ : S.Emb) :
    resCard (l.above σ).1.Comp = p.val ^ Function.minimalPeriod l.perm σ
  res (σ : S.Emb) : resField (l.above σ).1.Comp →+* l.ground.k
  digit_zero (σ : S.Emb) (x : integers (l.above σ).1.Comp) :
    (emb σ x).digit 0 = res σ (IsLocalRing.residue _ x)
  range_res (σ : S.Emb) :
    Set.range (res σ) = {x | x ^ (p.val ^ Function.minimalPeriod l.perm σ) = x}

variable {l} (D : l.Dictionary)

def Dictionary.equiv : l.J ≃ₜ* AtPrime S.n F p where
  toFun := l.localize
  invFun := l.rise
  left_inv := D.rise_localize
  right_inv := D.localize_rise
  map_mul' := map_mul _
  continuous_toFun := D.continuous_localize
  continuous_invFun := D.continuous_rise

lemma Dictionary.gauge_rise (σ : S.Emb) (g) :
    J.gauge (l.rise g) σ =
      GeneralLinearGroup.map (D.emb σ).toRingHom (g (l.above σ)) := by
  rw [← D.map_localize, D.localize_rise]

end FieldSetup.Scope

class HaveDictionary : Prop where
  law {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : Nonempty l.Dictionary

def FieldSetup.Scope.dict [HaveDictionary] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) : l.Dictionary :=
  Classical.choice (HaveDictionary.law l)

end OAI.NumberTheory.Langlands.LatticeModifications
