module

public import OAI.NumberTheory.Langlands.RingModel
public import OAI.ArithmeticGeometry.Langlands.DVRLog
public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import OAI.NumberTheory.Langlands.Tilt.Kummer

/-!
# Realization of period rings from FF rings

Interface between FF theory and period rings for users needing both (and
part of our construction):

* `BdRPlus.ofCircle p` realizes BdR+ as the completion of `FF.Bt .unit`
  at the kernel of θ.
* `BCris.ofPlus p` realizes BCris as `FF.Bt .allPlus` with t inverted.
* The map from BSt to BdR sends z to the log of [p-flat]/p, and we have
  the corresponding Kummer action.

`[PeriodRealization]` is a class of data over `[PeriodRings] [PeriodRingModel]`
and `[FF.Theory] [FF.Theta]`. Often also `[FF.TLaws]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open FF

variable [PeriodRings] [PeriodRingModel] [FF.Theory] [FF.Theta]

/-- The ratio [p-flat]/p. -/
def BSt.ratio (p : ℕ) [Fact p.Prime] : Bt p (Cp p) .unit :=
  (p : ℚ_[p])⁻¹ • B.teich p _ (Tilt.pFlat p).val

/-- FF realization data in compatible period rings. -/
class PeriodRealization where
  ofCircle (p : ℕ) [Fact p.Prime] : Bt p (Cp p) .unit →ₐ[ℚ_[p]] BdRPlus p
  ofPlus (p : ℕ) [Fact p.Prime] : Bt p (Cp p) .allPlus →ₐ[ℚ_[p]] BCris p
  ofCircle_t (p : ℕ) [Fact p.Prime] : ofCircle p (t ..) = BdRPlus.t p
  ofPlus_t (p : ℕ) [Fact p.Prime] : ofPlus p (t ..) = BCris.t p
  theta_ofCircle {p : ℕ} [Fact p.Prime] (x) :
    BdRPlus.theta p (ofCircle p x) = theta p _ x
  smul_ofCircle {p : ℕ} [Fact p.Prime] (g : Gp p) (x) :
    g • ofCircle p x = ofCircle p (g • x)
  smul_ofPlus {p : ℕ} [Fact p.Prime] (g : Gp p) (x) :
    g • ofPlus p x = ofPlus p (g • x)
  phi_ofPlus {p : ℕ} [Fact p.Prime] (x) :
    BCris.phi p (ofPlus p x) = ofPlus p (B.frob p _ x)
  map_ofPlus {p : ℕ} [Fact p.Prime] (x) :
    algebraMap _ (BdR p) (ofPlus p x) =
      algebraMap _ _ (ofCircle p (B.res p _ (Region.le_allPlus _) x))
  clear {p : ℕ} [Fact p.Prime] (x : BCris p) :
    ∃ (n : ℕ) (y : _), ofPlus p y = BCris.t p ^ n * x
  map_z (p : ℕ) [Fact p.Prime] :
    algebraMap _ (BdR p) (BSt.z p) =
      algebraMap _ _ ((BdRPlus.dvr p).log (ofCircle p (BSt.ratio p)))
  kummer {p : ℕ} [Fact p.Prime] (g : Gp p) :
    g • BSt.z p = BSt.z p + (Tilt.kummerP p g : ℚ_[p]) • BSt.t p

namespace BdRPlus
export PeriodRealization (ofCircle ofCircle_t theta_ofCircle smul_ofCircle)
end BdRPlus

namespace BCris
export PeriodRealization (ofPlus ofPlus_t smul_ofPlus phi_ofPlus map_ofPlus clear)
end BCris

namespace BSt
export PeriodRealization (map_z kummer)
end BSt

variable [PeriodRealization] [FF.TLaws] (p : ℕ) [Fact p.Prime]

/-- The period rings as a DVR hull. -/
def BdRPlus.hull : DVRHull (FF.theta p (Cp p)) (FF.t p (Cp p) .unit) where
  O := BdRPlus p
  K := BdR p
  ι := ofCircle p
  res := BdRPlus.theta p
  res_ι := theta_ofCircle
  dvr := ofCircle_t p ▸ dvr p
  base := ⟨theta_surjective, fun _ => theta_eq_zero_iff _⟩

namespace BdRPlus

theorem ofCircle_injective : Function.Injective (ofCircle p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact TLawsAt.sep fun n => ((hull p).pow_dvd_ι x n).mp (by
    change _ ∣ ofCircle p x
    rw [hx]
    exact dvd_zero _)

end BdRPlus

namespace BCris

private theorem comp_injective {x y} (h' :
    algebraMap _ (BdR p) (ofPlus p x) = algebraMap _ _ (ofPlus p y)) : x = y := by
  rw [map_ofPlus, map_ofPlus] at h'
  exact B.res_injective _ (BdRPlus.ofCircle_injective p (BdRPlus.injective p h'))

theorem ofPlus_injective : Function.Injective (ofPlus p) :=
  fun _ _ h => comp_injective p (congrArg _ h)

theorem injective_of_realization : Function.Injective (algebraMap (BCris p) (BdR p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, a, ha⟩ := clear x
  have : a = 0 := comp_injective p (by rw [ha, map_mul, hx, mul_zero, map_zero, map_zero])
  exact ((isUnit_t p).pow n).mul_right_eq_zero.mp (by rw [← ha, this, map_zero])

end BCris

end OAI.NumberTheory.Langlands
