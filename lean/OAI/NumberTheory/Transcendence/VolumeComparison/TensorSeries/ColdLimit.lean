module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.CoefficientBound
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.FinitePlaces

/-!
# Frost

The companion to Breeze, again an interpolation seam.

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

open PriceSelection
attribute [local instance] primes_fact

variable {t : ℝ} [PadicSchanuel.LocalWeights.HasFullValueGroup] {p : Nat.Primes}

abbrev rink (g : Fountain p.val) := Dock.ice p .full g.deluge.lift

class Frost : Prop where
  echo
    {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
    {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
    {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
    (T : TensorSeries M X i d S s C)
    {t : ℝ} [PadicSchanuel.LocalWeights.HasFullValueGroup] {p : Nat.Primes}
    (g : Fountain p.val) (z : Slip F p t) (h : ℝ)
    {W : J → ℝ} (hw : ∀ j, s.h p (z.1.comp i) j < W j)
    {slot : J → ℕ} (hinj : Function.Injective slot) {wind : J → ℕ+}
    {x : J → ℂ_[p.val]} (hx : ∀ j, ‖x j‖ = rad e W j)
    (nz : vec (((rink g).port z.1 (g.swirl slot wind x)).evalM T.board) ≠ 0) :
    T.Signal h z W (T.pulse (rink g) z.1 z.2 (g.swirl slot wind x) h)

omit [Fintype J] in
theorem swirl_norm (g : Fountain p.val) (slot : J → ℕ) (wind : J → ℕ+) x j :
    ‖g.swirl slot wind x j‖ = ‖x j‖ := by
  rw [Fountain.swirl,norm_mul,norm_pow,norm_glaze]
  change _ * OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (g.phase (slot j)) ^ _ = _
  rw [g.norm,one_pow,mul_one]

omit [PadicSchanuel.LocalWeights.HasFullValueGroup] [Fintype J] in
theorem slosh_rounded {A k : ℝ} (ha : 0 < A) (hk : 0 ≤ k)
    {W : J → ℝ} (hw : Rounded S A k W) : Slosh S A W (1/(2*k)) := by
  refine ⟨by positivity,fun j => ?_⟩
  rw [show A * W j - S j = A * (W j - S j / A) by
    rw [mul_sub,mul_div_cancel₀ _ ha.ne'], abs_mul, abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_left (hw j) ha.le).trans ?_
  rw [mul_left_comm,mul_div_cancel₀ _ ha.ne']

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
  {V : Set RPlace} {r : Roof F V}

variable {T}

theorem focusHead [Frost] {A h : ℝ} {z : Slip F p t} {c}
    (rc : T.Receipt r.bench A h z c) (ha : 1 ≤ A) (ht : t = A*d.lam)
    (good : s.Good S A p (z.1.comp i))
    (g : Fountain p.val) {W : J → ℝ} (hw : Rounded S A d.k W)
    {slot : J → ℕ} (hinj : Function.Injective slot) {wind : J → ℕ+}
    {x : J → ℂ_[p.val]} (hx : ∀ j, ‖x j‖ = rad e W j)
    (nz : vec (((rink g).port z.1 (g.swirl slot wind x)).evalM T.board) ≠ 0) :
    |T.pulse (rink g) z.1 z.2 (g.swirl slot wind x) h - T.target r.bench| ≤ c + 3 * T.bit A := by
  have ap := zero_lt_one.trans_le ha
  have w := slosh_rounded ap d.k_pos.le hw
  have q : 1/(2*d.k) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith [d.k_ge])
  have cost : 5*C*(1/(2*d.k)) ≤ 3*T.bit A := by
    have := T.pos
    have := d.k_pos
    unfold bit
    field_simp
    linarith
  let : CompleteSpace SpreadDescent := g.deluge.complete
  have radius j := (swirl_norm g slot wind x j).trans (hx j)
  rw [abs_le]
  constructor
  · have safe := (T.slosh_margin ap good w q).safe T.dep ap
    linear_combination rc.low w (Frost.echo T g z h safe hinj hx nz) + cost
  · have hx' : Inside e s.m W (g.swirl slot wind x) :=
      ⟨fun j => (radius j).le, fun j _ => radius j⟩
    linear_combination rc.upper ap ht good w q (rink g) hx' nz + cost

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
