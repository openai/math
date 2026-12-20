module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Beam
public import OAI.NumberTheory.RankCircuits.XL.North.CyclHat
public import OAI.NumberTheory.RankCircuits.XL.Auto.Duo
import OAI.NumberTheory.RankCircuits.XL.North.Global

/-!
# Action on the field

The group `CX` couples the adelic group with the automorphism group of ℂ
via the cyclotomic character. We combine the adelic (`ker dpos`) action
with the coefficientwise Galois action on q expansions.

As with the sections action we totalize the definition (trivial without
`Weighted`).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

def cyclC : Gal(ℂ/ℚ) →* UnitHat := cyclHat.comp resC

/-- The group acting on X. -/
abbrev CX := Duo cyclC

/-- The group acting on V. -/
abbrev CV := Duo cyclHat

def cxCV : CX →* CV := Duo.map resC (fun _ => rfl)

lemma surjective_cxCV : Function.Surjective cxCV :=
  Duo.map_surjective _ _ surjective_resC

@[simp] lemma cxCV_ga (a : CX) : (cxCV a).ga = a.ga := rfl
@[simp] lemma cxCV_base (a : CX) : (cxCV a).base = resC a.base := rfl
@[simp] lemma cxCV_diag (σ) : cxCV (Duo.diag cyclC σ) = Duo.diag cyclHat (resC σ) :=
  Duo.map_diag ..
@[simp] lemma cxCV_rat (g) : cxCV (Duo.rat cyclC g) = Duo.rat cyclHat g :=
  Duo.map_rat ..
@[simp] lemma cxCV_incl (g) : cxCV (Duo.incl cyclC g) = Duo.incl cyclHat g :=
  Duo.map_incl ..

lemma surjective_cyclC : Function.Surjective cyclC :=
  surjective_cyclHat.comp surjective_resC

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

lemma cyclC_res (n : ℕ) [NeZero n] (σ : Gal(ℂ/ℚ)) :
    UnitHat.res n (cyclC σ) = cyc n σ.toRingEquiv :=
  cyc_unique _ _ (fun _ h => cyclHat_pow_complex σ h)

def breath (a : CX) := a.ga * (ig (KA.diagA (cyclC a.base)))⁻¹

lemma breath_dpos (a : CX) : dpos (breath a) = 1 := by simp [breath, a.eqn]

lemma breath_mul (a b : CX) :
    breath (a*b) = breath a * twistA (cyclC a.base) (breath b) := by
  simp [breath, twistA_eq, mul_assoc]

variable [Weighted]

def companionAux (a : CX) : X →+* X :=
  (beamAct (breath a)).comp (diagAct a.base)

def companionTrue : CX →* (X →+* X) where
  toFun := companionAux
  map_one' := RingHom.ext fun x => by
    simp [companionAux, breath, diagAct_one, beam_one]
  map_mul' a b := RingHom.ext fun x => by
    change beamAct (breath (a*b)) (diagAct (a.base*b.base) x) =
      beamAct (breath a) (diagAct a.base (beamAct (breath b) (diagAct b.base x)))
    rw [diag_beam _ _ (fun n _ => cyclC_res n _) (breath_dpos b),
      breath_mul, diagAct_mul,
      beam_mul (breath_dpos a) ((twistA_dpos ..).trans (breath_dpos b))]

end FieldChart

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic FieldChart

open scoped Classical in
def companion : CX →* (X →+* X) :=
  stopDelta (if _ : Weighted then companionTrue else 1)

instance : MulSemiringAction CX X where
  smul a x := companion a x
  one_smul x := show companion 1 x = x by rw [map_one]; rfl
  mul_smul a b x := show companion (a*b) x = companion a (companion b x) by
    rw [map_mul]; rfl
  smul_zero a := map_zero (companion a)
  smul_one a := map_one (companion a)
  smul_add a := map_add (companion a)
  smul_mul a := map_mul (companion a)

lemma companion_apply (a) (x) : companion a x = a • x := rfl

namespace FieldChart

variable [Weighted]

lemma companion_smul (a : CX) (x : X) :
    a • x = beamAct (breath a) (diagAct a.base x) := by
  rw [← companion_apply, companion, stopDelta_eq, dite_eq_left (inferInstance : Weighted)]
  rfl

lemma companion_diag (σ) (x : X) : Duo.diag cyclC σ • x = diagAct σ x := by
  simp [companion_smul, breath, beam_one]

lemma companion_beam {a : CX} (ha : a.base = 1) (x : X) :
    a • x = beamAct a.ga x := by
  simp [companion_smul, breath, ha, diagAct_one]

lemma companion_rat (g) (x : X) : Duo.rat cyclC g • x = ratAct g x := by
  rw [companion_beam (by rfl), Duo.rat_ga, beam_rat]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
