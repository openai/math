module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Bias

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

lemma char_cancel' {M : Type} [CommMonoid M] (r : G p →* M) (g) : r g⁻¹ * r g = 1 :=
  (mul_comm ..).trans (char_cancel r g)

namespace Face
variable (E : Face p)

def α : G p →* F p where
  toFun g := E.r.rho g 0 0
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul,mm,E.upper,mul_zero,add_zero]

def β : G p →* F p where
  toFun g := E.r.rho g 1 1
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul,mm,E.upper,zero_mul,zero_add]

lemma ctα : Continuous E.α := E.r.continuous.matrix_elem 0 0
lemma ctβ : Continuous E.β := E.r.continuous.matrix_elem 1 1

lemma pair (g) : E.α g * E.β g = ω p g := pair_eq E.r (E.upper g)

lemma ne_tau : E.α (tau p) ≠ E.β (tau p) := pair_ne E.odd E.r (E.upper _)

def σ := E.α * rev E.β
def σ' := E.β * rev E.α

lemma ctσ : Continuous E.σ := E.ctα.mul (rev_cont E.ctβ)
lemma ctσ' : Continuous E.σ' := E.ctβ.mul (rev_cont E.ctα)

lemma σ_val (g) : E.σ g = E.α g * E.β g⁻¹ := rfl
lemma σ'_val (g) : E.σ' g = E.β g * E.α g⁻¹ := rfl

lemma σ_tau : E.σ (tau p) ≠ 1 := fun h =>
  E.ne_tau (mul_right_cancel₀ (char_ne E.β (tau p)⁻¹) (h.trans (char_cancel _ _).symm))

lemma σ'_tau : E.σ' (tau p) ≠ 1 := fun h =>
  E.ne_tau.symm (mul_right_cancel₀ (char_ne E.α (tau p)⁻¹) (h.trans (char_cancel _ _).symm))

def run (g : G p) := E.r.rho g 0 1 * E.β g⁻¹

lemma run_zero (g) : E.run g = 0 ↔ E.r.rho g 0 1 = 0 :=
  mul_eq_zero_iff_right (char_ne E.β g⁻¹)

lemma run_tip : Tip E.σ E.run where
  cont := (E.r.continuous.matrix_elem 0 1).mul (rev_cont E.ctβ)
  law g h := by
    rw [run,map_mul,mm,mul_inv_rev,map_mul,add_mul,mul_assoc _ (E.r.rho h 1 1),
      show E.r.rho h 1 1 = E.β h from rfl, ← mul_assoc (E.β h),char_cancel,one_mul,
      add_comm,run,σ_val,run,show E.r.rho g 0 0 = E.α g from rfl]
    ring
  pinned _ := (E.run_zero _).mpr E.diagonal

def βz : G p →* ℤ_[p] := (teich p).comp E.β
def αz : G p →* ℤ_[p] := χ p * rev E.βz

lemma βz_val (g) : E.βz g = teich p (E.β g) := rfl
lemma αz_val (g) : E.αz g = χ p g * E.βz g⁻¹ := rfl

lemma redβ (g) : 𝔯 p (E.βz g) = E.β g := red_teich _

lemma redα (g) : 𝔯 p (E.αz g) = E.α g := by
  rw [αz_val,map_mul,redβ,show 𝔯 p (χ p g) = ω p g from rfl,
    ← E.pair,mul_assoc,char_cancel,mul_one]

lemma pairz (g) : E.αz g * E.βz g = χ p g := by
  rw [αz_val,mul_assoc,char_cancel',mul_one]

lemma ctβz : Continuous E.βz :=
  (continuous_of_discreteTopology (f := teich p)).comp E.ctβ

lemma ctαz : Continuous E.αz := (χ_cont p).mul (rev_cont E.ctβz)

def rise (g : G p) := E.αz g * E.βz g⁻¹
def sink (g : G p) := E.βz g * E.αz g⁻¹

lemma red_rise (g) : 𝔯 p (E.rise g) = E.σ g := by rw [rise,map_mul,redα,redβ,σ_val]

lemma red_sink (g) : 𝔯 p (E.sink g) = E.σ' g := by rw [sink,map_mul,redβ,redα,σ'_val]

/-- Exceptional upper direction. -/
def NorthRow := E.σ = ω p

/-- Exceptional lower direction (not mutually exclusive). -/
def SouthRow := E.σ' = ω p

lemma north (h : E.NorthRow) : E.rise = χ p := by
  funext g
  have e := DFunLike.congr_fun h g
  rw [σ_val, ← E.pair] at e
  have b := mul_left_cancel₀ (char_ne _ _) e
  have bz : E.βz g⁻¹ = E.βz g := congrArg (teich p) b
  rw [rise,bz,pairz]

lemma south (h : E.SouthRow) (g) :
    E.sink g = χ p g * tiltChar p g := by
  have e : E.β g ^ 2 = ω p g ^ 2 := by
    rw [sq,sq]
    calc
      _ = E.σ' g * ω p g := by
        rw [σ'_val, ← E.pair, ← mul_assoc,mul_assoc (E.β g) (E.α g⁻¹),
            char_cancel',mul_one]
      _ = _ := by rw [show E.σ' = ω p from h]
  have ez : E.βz g ^ 2 = teich p (ω p g)^2 := by rw [βz_val,← map_pow,e,map_pow]
  rw [sink,αz_val,inv_inv,mul_left_comm, ← sq,ez,tiltChar_val,mul_pow,
    ← mul_assoc (χ p g),sq (χ p g⁻¹), ← mul_assoc (χ p g),
    char_cancel,one_mul]

end Face
end OAI.NumberTheory.RankCircuits.XL.Pit
