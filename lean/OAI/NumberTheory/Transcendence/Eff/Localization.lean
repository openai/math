module

public import OAI.NumberTheory.Transcendence.Eff.AlgOps
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# Effective localization

Localization elements represented via numerator/denominator. Thus enumeration
if ring and denominators enumerable, and all ring operations. Equality is
semidecidable if so in the ring (and can multiply and enumerate denominators).
Decidable equality e.g. if decidable in the ring and localizing at
nonzerodivisors.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.LocalizationEff

open scoped nonZeroDivisors

local macro "LOC " R:ident ppSpace M:ident " : " c:ident ", " t:term : term =>
  `(ALL ($R:ident : Type*) [$c $R] [ERep $R] ($M:ident : Submonoid $R), $t)

@[effect] lemma mk :
    Can (LOC R M : CommMonoid, getE (Localization.mk (S := M))) := by
  eff_intro' R M x y
  eff_use (x,y)
  · eff
  · rfl

@[effect] lemma mk' :
    Can (LOC R M : CommSemiring,
      getE (IsLocalization.mk' (M := M) (Localization M))) := by
  eff_intro' R M
  rw [← Localization.mk_eq_mk']
  eff

@[effect] lemma split :
    Can (LOC R M : CommMonoid, INPUT z : Localization M, ALL A,
      eCase (INPUT (x : R) (y : M), ALL _ : z = Localization.mk x y, A) ⟶ₑ
      splitOnE z A) := by
  eff_intro' R M (z,h) A +a
  eff_change A
  eff_obtain p e := h
  eff_apply a p.1 p.2 e.symm <;> eff

@[effect] lemma enum :
    Can (LOC R M : CommMonoid,
      enumerate R ⟶ₑ enumerate M ⟶ₑ enumerate (Localization M)) := by
  eff_intro' R M
  eff_enum fun p : R × M => Localization.mk p.1 p.2
  · intro z
    exact Localization.induction_on z (fun p => ⟨p,rfl⟩)
  · eff
  · eff

@[effect] lemma semiEq :
    Can (LOC R M : CommMonoid,
      enumerate M ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ semiEqE R ⟶ₑ
      semiEqE (Localization M)) := by
  eff_intro' R M x y
  eff_destruct! x with [_ _]
  eff_destruct! y with [_ _]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  eff

lemma decEq :
    Can (LOC R M : CommRing, ALL _ : M ≤ R⁰,
      getE (fun x y : R => x * y) ⟶ₑ decEqE R ⟶ₑ decEqE (Localization M)) := by
  eff_intro' R M h x y
  eff_destruct! x with [_ _]
  eff_destruct! y with [_ _]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq,
    (IsLocalization.injective _ h).eq_iff]
  eff

@[effect] lemma one :
    Can (LOC R M : CommMonoid, getE (1 : R) ⟶ₑ getE (1 : Localization M)) := by
  eff_intro' R M
  rw [← Localization.mk_one]
  eff

@[effect] lemma mul :
    Can (LOC R M : CommMonoid,
      getE (fun x y : R => x * y) ⟶ₑ getE (fun x y : Localization M => x * y)) := by
  eff_intro' R M x y
  eff_destruct! x with [_ _]
  eff_destruct! y with [_ _]
  rw [Localization.mk_mul]
  eff

@[effect] lemma zero :
    Can (LOC R M : CommMonoidWithZero,
      getE (1 : R) ⟶ₑ getE (0 : R) ⟶ₑ getE (0 : Localization M)) := by
  eff_intro' R M
  rw [← Localization.mk_zero 1]
  eff

@[effect] lemma add :
    Can (LOC R M : CommSemiring,
      getE (fun x y : R => x + y) ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      getE (fun x y : Localization M => x + y)) := by
  eff_intro' R M x y
  eff_destruct! x with [_ _]
  eff_destruct! y with [_ _]
  rw [Localization.add_mk]
  eff

@[effect] lemma neg :
    Can (LOC R M : CommRing,
      getE (fun x : R => -x) ⟶ₑ getE (fun x : Localization M => -x)) := by
  eff_intro' R M x
  eff_destruct! x with [_ _]
  rw [Localization.neg_mk]
  eff

@[effect] lemma smul :
    Can (LOC R M : CommMonoid,
      ALL (S : Type*) [ERep S] [SMul S R] [IsScalarTower S R R],
      smulOps S R ⟶ₑ smulOps S (Localization M)) := by
  eff_intro' R M S s x
  eff_destruct! x with [_ _]
  rw [Localization.smul_mk]
  eff

@[effect] lemma algebra :
    Can (LOC R M : CommSemiring,
      ALL (S : Type*) [CommSemiring S] [ERep S] [Algebra S R],
      getE (1 : R) ⟶ₑ getE (algebraMap S R) ⟶ₑ getE (algebraMap S (Localization M))) := by
  eff_intro' R M S x
  eff_change getE (Localization.mk (algebraMap S R x) (1 : M))
  eff

local macro "RE " R:ident " : " c:ident ", " t:term : term =>
  `(ALL ($R:ident : Type*) [$c $R] [ERep $R], $t)

/-- To compute lifts, need multiplication in target and inversion on
the images of denominators. -/
@[effect] lemma lift :
    Can (LOC R M : CommSemiring, RE S : CommSemiring, INPUT g : R →+* S,
      ALL hg : ∀ y : M, IsUnit (g y),
      getE (fun x y : S => x * y) ⟶ₑ (INPUT y : M, getE (hg y).unit) ⟶ₑ
      getE (IsLocalization.lift (S := Localization M) hg)) := by
  eff_intro' R M S g hg +_ +unit z
  eff_destruct! z with [x y]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk']
  eff_change getE (g x * (hg y).unit.inv)
  eff_have h := unit y
  · eff
  eff_have : getE (hg y).unit.inv
  · eff_apply h eff_snd
  eff

@[effect] lemma map :
    Can (LOC R M : CommSemiring, LOC S N : CommSemiring,
      INPUT g : R →+* S, ALL hg : M ≤ N.comap g,
      getE (IsLocalization.map (S := Localization M) (Localization N) g hg)) := by
  eff_intro' R M S N g hg z
  eff_destruct! z with [_ _]
  rw [Localization.mk_eq_mk', IsLocalization.map_mk']
  eff

/-! ## Localization away from one element -/

@[effect] lemma submonoid_pow :
    Can (RE R : Monoid, mulOps R ⟶ₑ INPUT x : R, getE (Submonoid.pow x)) := by
  eff_intro' R x n
  rw [Submonoid.pow_apply]
  eff

@[effect] lemma powers_enum :
    Can (RE R : Monoid, mulOps R ⟶ₑ INPUT x : R, enumerate (Submonoid.powers x)) := by
  eff_intro' R x
  eff_enum Submonoid.pow x
  · intro y
    obtain ⟨n,h⟩ := (Submonoid.mem_powers_iff ..).mp y.prop
    exact ⟨n,Subtype.ext h⟩
  · eff
  · eff

@[effect] lemma powers_mem :
    Can (RE R : Monoid, mulOps R ⟶ₑ semiEqE R ⟶ₑ
      INPUT x y : R, semi (y ∈ Submonoid.powers x)) := by
  eff_intro' R x y
  rw [Submonoid.mem_powers_iff]
  eff

@[effect] lemma away_decEq :
    Can (RE R : CommRing, ALL [NoZeroDivisors R],
      getE (fun x y : R => x * y) ⟶ₑ getE (0 : R) ⟶ₑ decEqE R ⟶ₑ
      INPUT x : R, decEqE (Localization.Away x)) := by
  eff_intro' R x
  eff_cases h : x = 0
  · eff
  · have : Subsingleton (Localization.Away x) :=
      IsLocalization.subsingleton (show 0 ∈ Submonoid.powers x by
        rw [← h]; exact Submonoid.mem_powers x)
    eff_intro y z
    eff_true
    exact Subsingleton.elim ..
  · eff_apply decEq _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors h) <;> eff

@[effect] lemma invSelf :
    Can (RE R : CommSemiring, getE (1 : R) ⟶ₑ
      INPUT x : R, getE (IsLocalization.Away.invSelf x : Localization.Away x)) := by
  unfold IsLocalization.Away.invSelf
  eff

@[effect] lemma away_lift :
    Can (RE R : CommSemiring, RE S : CommSemiring,
      INPUT g : R →+* S, ALL (x : R) (hg : IsUnit (g x)),
      getE (fun x y : S => x * y) ⟶ₑ (INPUT y : S, ALL h : IsUnit y, getE h.unit) ⟶ₑ
      getE (IsLocalization.Away.lift (S := Localization.Away x) x hg)) := by
  unfold IsLocalization.Away.lift
  eff

@[effect] lemma awayLift :
    Can (RE R : CommSemiring, RE S : CommSemiring,
      INPUT g : R →+* S, ALL (x : R) (hg : IsUnit (g x)),
      getE (fun x y : S => x * y) ⟶ₑ (INPUT y : S, ALL h : IsUnit y, getE h.unit) ⟶ₑ
      getE (Localization.awayLift g x hg)) := by
  unfold Localization.awayLift
  eff

@[effect] lemma away_map :
    Can (RE R : CommSemiring, RE S : CommSemiring, INPUT g : R →+* S, ALL x : R,
      getE (IsLocalization.Away.map (Localization.Away x) (Localization.Away (g x)) g x)) := by
  unfold IsLocalization.Away.map
  eff

@[effect] lemma awayMap :
    Can (RE R : CommSemiring, RE S : CommSemiring,
      INPUT g : R →+* S, ALL x : R, getE (Localization.awayMap g x)) := by
  unfold Localization.awayMap
  eff

/-! ## Fraction ring -/

@[effect] lemma nonZero_mem :
    Can (RE R : MonoidWithZero, ALL [NoZeroDivisors R] [Nontrivial R],
      decEqE R ⟶ₑ getE (0 : R) ⟶ₑ INPUT x : R, getE (x ∈ R⁰)) := by
  eff_intro' R x
  rw [mem_nonZeroDivisors_iff_ne_zero]
  eff

@[effect] lemma fraction_decEq :
    Can (RE R : CommRing,
      getE (fun x y : R => x * y) ⟶ₑ decEqE R ⟶ₑ decEqE (FractionRing R)) := by
  eff_intro' R
  eff_apply decEq R _ le_rfl <;> eff

@[effect] lemma fraction_inv :
    Can (RE R : CommRing, ALL [IsDomain R],
      decEqE R ⟶ₑ getE (0 : R) ⟶ₑ getE (fun x : FractionRing R => x⁻¹)) := by
  eff_intro' R x
  eff_destruct! x with [a b]
  eff_cases h : a = 0
  · eff
  · eff_via Localization.mk a b
    · eff
    · rw [h, Localization.mk_zero, inv_zero]
  · eff_via Localization.mk b.val (⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ : R⁰)
    · eff
    · rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div, inv_div]

@[effect] lemma fraction_lift :
    Can (RE R : CommRing, RE S : Field, ALL [IsDomain R],
      INPUT g : R →+* S, ALL hg : Function.Injective g,
      getE (fun x y : S => x * y) ⟶ₑ (INPUT y : S, ALL h : IsUnit y, getE h.unit) ⟶ₑ
      getE (IsFractionRing.lift (K := FractionRing R) hg)) := by
  unfold IsFractionRing.lift
  eff

@[effect] lemma fraction_map :
    Can (RE R : CommRing, RE S : CommRing, ALL [IsDomain S],
      INPUT g : R →+* S, ALL hg : Function.Injective g,
      getE (IsFractionRing.map hg : FractionRing R →+* FractionRing S)) := by
  unfold IsFractionRing.map
  eff

/-! ## Tests -/

example :
    Can (RE R : CommRing, enumRing R ⟶ₑ
      INPUT x : R, enumRing (Localization.Away x) ∧ₑ
      getE (algebraMap R (Localization.Away x))) := by
  eff

example :
    Can (RE R : CommRing, ALL [IsDomain R], enumRing R ⟶ₑ decEqE R ⟶ₑ
      enumField (FractionRing R)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective.LocalizationEff
