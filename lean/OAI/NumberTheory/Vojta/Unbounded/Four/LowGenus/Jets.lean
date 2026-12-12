module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Orders
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Wronskian

/-!
# Local derivatives and jets

A derivation regular at a place and lowering order on some function
is a nonvanishing vector field there. Thus, for regular functions,
vanishing of jet evaluations forces high order.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

/-- A vector field regular and nonvanishing at P.
The nonvanishing is expressed here via a function whose order drops. -/
public structure Live (δ : Derivation K F F) (P : Place F) : Prop where
  reg {z} : P.Reg z → P.Reg (δ z)
  drop : ∃ z, δ z ≠ 0 ∧ P.ord (δ z) < P.ord z

namespace Live

variable {δ : Derivation K F F} {P : Place F} {z t : F}

private theorem log_id (δ : Derivation K F F) {u : F}
    (ht : t ≠ 0) (hu : u ≠ 0) (n : ℤ) :
    t * δ (t^n * u) / (t^n * u) = C n * δ t + (δ u * u⁻¹) * t := by
  rw [δ.leibniz, δ.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, zpow_sub₀ ht, zpow_one, map_intCast]
  have := zpow_ne_zero n ht
  field_simp
  ring

variable [PlaceTheory] [IsCurve F]

public theorem of_unit (reg : ∀ {z}, P.Reg z → P.Reg (δ z))
    (hz : P.Reg z) (unit : P.res (δ z) ≠ 0) : Live δ P := by
  obtain ⟨ne, ord⟩ := P.res_ne_zero_iff.mp unit
  refine ⟨reg, z - C (P.res z), ?_⟩
  rw [map_sub, δ.map_algebraMap, sub_zero, ord]
  refine ⟨ne, ?_⟩
  rcases P.van_sub_res hz with eq | pos
  · have := congrArg δ eq
    rw [map_sub, δ.map_algebraMap, sub_zero, map_zero] at this
    exact absurd this ne
  · exact pos

private theorem log_res (h : Live δ P) (ht : P.ord t = 1) (hz : z ≠ 0) :
    P.Reg (t * δ z / z) ∧ P.res (t * δ z / z) = (P.ord z : K) * P.res (δ t) := by
  have vt : P.Van t := .inr (by omega)
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  generalize hn : P.ord z = n
  let u := z / t^n
  have tn := zpow_ne_zero n t0
  have u0 := div_ne_zero hz tn
  have ou : P.ord u = 0 := by
    rw [show u = _ / _ from rfl, P.ord_div hz tn, P.ord_zpow, hn, ht, mul_one, sub_self]
  have vu := P.van_mul (P.reg_mul (h.reg ou.ge) (P.reg_inv_iff.mpr ou.le)) vt
  have rt := h.reg (P.reg_of_van vt)
  have rc := P.reg_algebraMap n
  rw [show z = t^n * u by exact (mul_div_cancel₀ z tn).symm, log_id δ t0 u0]
  refine ⟨P.reg_add (P.reg_mul rc rt) (P.reg_of_van vu), ?_⟩
  rw [P.res_add (P.reg_mul rc rt) (P.reg_of_van vu),
    (P.res_eq_zero_iff (P.reg_of_van vu)).mpr vu, add_zero,
    P.res_mul rc rt, P.res_algebraMap]

private theorem speed (h : Live δ P) (ht : P.ord t = 1) : P.res (δ t) ≠ 0 := by
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  obtain ⟨z, ne, lt⟩ := h.drop
  have z0 : z ≠ 0 := by rintro rfl; simp at ne
  obtain ⟨reg, eq⟩ := h.log_res ht z0
  intro zero
  rw [zero, mul_zero, P.res_eq_zero_iff reg, P.van_iff (div_ne_zero (mul_ne_zero t0 ne) z0),
    P.ord_div (mul_ne_zero t0 ne) z0, P.ord_mul t0 ne] at eq
  omega

private theorem order (h : Live δ P) (hz : P.ord z ≠ 0) :
    δ z ≠ 0 ∧ P.ord (δ z) = P.ord z - 1 := by
  have z0 := P.ne_zero_of_ord_ne hz
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq 1
  have ne : P.res (t * δ z / z) ≠ 0 := by
    rw [(h.log_res ht z0).2]
    exact mul_ne_zero (by exact_mod_cast hz) (h.speed ht)
  have d : δ z ≠ 0 := by intro e; simp [e] at ne
  have eq := (P.res_ne_zero_iff.mp ne).2
  rw [P.ord_div (mul_ne_zero t0 d) z0, P.ord_mul t0 d] at eq
  exact ⟨d, by omega⟩

open OAI.RingTheory.Derivation

omit [PlaceTheory] [IsCurve F] in
public theorem reg_iteratedDerivation (h : Live δ P) (hz : P.Reg z) (i : ℕ) : P.Reg (iteratedDerivation δ i z) := by
  induction i with
  | zero => exact hz
  | succ i ih => rw [iteratedDerivation_succ']; exact h.reg ih

/-- If all the first m jet evaluations vanish, the order is at least m. -/
public theorem vanishing (h : Live δ P) (hz : P.Reg z) (ne : z ≠ 0)
    {m : ℕ} (jet : ∀ i < m, P.res (iteratedDerivation δ i z) = 0) : m ≤ P.ord z := by
  induction m generalizing z with
  | zero => rw [Nat.cast_zero]; exact hz
  | succ m ih =>
    have pos := jet 0 (by omega)
    rw [iteratedDerivation_zero, P.res_eq_zero_iff hz, P.van_iff ne] at pos
    obtain ⟨d, eq⟩ := h.order pos.ne'
    have := ih (h.reg hz) d (fun i hi => jet (i+1) (by omega))
    omega

end Live
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
