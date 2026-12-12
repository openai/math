module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.CoefficientChoice
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Spread
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ColumnTransfer
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.SetupProof

/-!
# The margin calculation

At a selected coefficient we invoke recovery via the spread from
`VolumeComparison.ThermalPrices.Spread`. Evaluate the recovery margin via value drop and
dimension surplus.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

variable {h A : ℝ} {l : ℕ} {a : J → ℤ} {B : ConicProfile F}

abbrev wires (M : PortLayout) (l : ℕ) := Fintype.card (amp (Fin l) M).port

theorem wires_cost (M : PortLayout) (l : ℕ) :
    Real.log (wires M l) = l * breadth M.port := by
  change breadth _ = _
  rw [breadth_amp, Fintype.card_fin]

theorem margin_cost (ha : 0 < A) (p : T.Pearl B A h l a) :
    B.margin (scene M X l h) (onward (amp (Fin l) M) (Fin l → X) h (push d A))
      (vec (T.crest l a)) (push d A) (wires M l) ≤
      (5*T.bit A)*l := by
  have cg : push d A * (breadth M.port - breadth X) ≤ T.bit A := by
    unfold push bit
    have := d.k_pos
    linear_combination (A/d.k)*T.gap
  unfold ConicProfile.margin
  rw [wires_cost, onward_log]
  have h1 := T.value_mul B p.length h a
  have h2 := T.value_mul B p.length (h+2*push d A) a
  rw [breadth_pi,Fintype.card_fin] at h1 h2
  linear_combination (l:ℝ)*p.drop - h1 + h2 + 2*(l:ℝ)*cg

theorem push_cost (ha : 0 < A) (l : ℕ) :
    Real.log 2 / (2 * push d A) * (A*d.lam)^2 * Real.log (wires M l)
    ≤ T.bit A * l := by
  have R := d.R_pos
  have k := d.k_pos
  have h : (A*d.lam)^2 * breadth M.port / push d A ≤ T.bit A :=
    (Test.gap_cost d (V := C/d.R) (T.dim.trans_eq (by field_simp)) ha).trans_eq
      (by unfold bit; field_simp)
  rw [wires_cost]
  refine le_of_eq_of_le (b := (Real.log 2 / 2) * _ * l) ?_ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))).trans
      (mul_le_of_le_one_left (T.bit_pos ha).le (by
        linarith [Real.log_le_self (show (0:ℝ) ≤ 2 from by norm_num)]))) (by positivity))
  ring

include T in
theorem wires_card (l : ℕ) : Fintype.card (Fin l → X) ≤ wires M l := by
  change _ ≤ Fintype.card (Fin l → M.port)
  rw [Fintype.card_fun,Fintype.card_fun]
  exact Nat.pow_le_pow_left T.card _

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} {r : Roof F V}
variable {t : ℝ} {D : Sheet B V t} {v : RPlace}

theorem recover (bridge : D.Bridge) (ha : 0 < A) (ht : t = A*d.lam)
    (p : T.Pearl B A h l a) (hv : v ∈ V) :
    B.log (scene M X l h) (vec (T.crest l a)) + t/2 * breadth (Fin l → X)
      - (16*T.bit A)*l ≤
      D.mean v hv (scene M X l h) (vec (T.crest l a))
        + t * ∑' w, if w = v then 0 else tailFee w (vec (T.crest l a)) := by
  subst t
  have ht := mul_pos ha d.lam_pos
  have hg : 0 < push d A := push_pos ha
  refine le_trans ?_ (bridge.deficit p.ne hg Fintype.card_pos
    (berth_spread _ _ (T.wires_card l) h hg.le) v hv)
  have cb : breadth (Fin l → X) ≤ Real.log (wires M l) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (T.wires_card l))
  have h3 : (({dyadic, none, v} : Finset RPlace).card : ℝ) ≤ 3 := by
    exact_mod_cast Finset.card_le_three
  have := T.bit_pos ha
  have cut := (mul_le_mul_of_nonneg_left (T.margin_cost ha p) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h3 (by positivity))
  linear_combination cut + T.push_cost ha l + (A*d.lam/2)*cb

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
