module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Growth
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology

variable {ι : Type}

/-- Parameters for one cloud limit.
* `U`: ultrafilter; the placement unit `step` tends to zero. In *Arithmetic estimates* B
  take `step = B⁻¹ᐟ²`. In *p-adic Schanuel* §7 take `step = (n B)⁻¹ᐟ²`.
* `t`: charge on log absolute value; positive, on some scale `O(step)`.
* `eps`: common upper bound on both, also `O(step)`.
-/
structure ChargeScale (ι : Type) extends Pace ι where
  step : ι → ℝ
  t : ι → ℝ
  step_pos (i) : 0 < step i
  step_le (i) : step i ≤ eps i
  t_pos (i) : 0 < t i
  t_le (i) : t i ≤ eps i
  bounded : ∃ C, ∀ i, eps i ≤ C * step i

variable (b : ChargeScale ι)

lemma ChargeScale.step_zero : Tendsto b.step b.U (𝓝 0) :=
  squeeze_zero (fun i => (b.step_pos i).le) b.step_le b.eps_zero

lemma ChargeScale.t_zero : Tendsto b.t b.U (𝓝 0) :=
  squeeze_zero (fun i => (b.t_pos i).le) b.t_le b.eps_zero

/-- Smaller coefficient field inside an ambient field with full value group. -/
structure DenseValueField [HasFullValueGroup] where
  K : Subfield ℂ
  round (x y : ℝ) (h : x < y) : ∃ z : ℂ, z ∈ K ∧
    Real.exp x ≤ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν z ∧ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν z ≤ Real.exp y

abbrev DenseValueField.full [HasFullValueGroup] : DenseValueField where
  K := ⊤
  round x y h := by
    obtain ⟨z, hz⟩ := OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.surj x
    exact ⟨z, trivial, hz.ge, hz.trans_le (Real.exp_le_exp.mpr h.le)⟩

/-- Type of valuation and coefficient field. -/
inductive ValuationType where
  | arch
  | frost [HasFullValueGroup] (box : DenseValueField)

/-- Absolute value. -/
abbrev ValuationType.v : ValuationType → AbsoluteValue ℂ ℝ
  | .arch => NormedField.toAbsoluteValue ℂ
  | @ValuationType.frost _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν

/-- Allowed coefficients. -/
abbrev ValuationType.K : ValuationType → Subfield ℂ
  | .arch => ⊤
  | @ValuationType.frost _ box => box.K

abbrev ValuationType.Price : ValuationType → ℝ → Type 1
  | .arch => Thermal
  | @ValuationType.frost _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ

open Tensor
def ValuationType.cost (f : ValuationType) {t : ℝ} (P : f.Price t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  match f with
  | .arch => Thermal.ρ P L x
  | @ValuationType.frost _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ρ P L x

lemma ValuationType.round (f : ValuationType) (x y : ℝ) (h : x < y) :
    ∃ z : ℂ, z ∈ f.K ∧ Real.exp x ≤ f.v z ∧ f.v z ≤ Real.exp y := by
  cases f with
  | frost box => exact box.round x y h
  | arch =>
    have hz : ValuationType.arch.v (Real.exp x) = Real.exp x := Complex.norm_of_nonneg (Real.exp_pos x).le
    exact ⟨Real.exp x, trivial, hz.ge, hz.trans_le (Real.exp_le_exp.mpr h.le)⟩

structure ValuedScale (ι : Type) extends ChargeScale ι where
  fire : ValuationType

abbrev ValuedScale.v (m : ValuedScale ι) := m.fire.v

abbrev ValuedScale.K (m : ValuedScale ι) := m.fire.K

abbrev ChargeScale.arch : ValuedScale ι := ⟨b, .arch⟩

abbrev ChargeScale.frost [HasFullValueGroup] (box : DenseValueField) : ValuedScale ι := ⟨b, .frost box⟩

@[elab_as_elim]
abbrev ValuedScale.split {motive : ValuedScale ι → Sort*} (m : ValuedScale ι)
    (arch : ∀ b : ChargeScale ι, motive b.arch)
    (frost : ∀ [HasFullValueGroup] (b : ChargeScale ι) (box : DenseValueField), motive (b.frost box)) : motive m :=
  ValuationType.rec (motive := fun f => motive ⟨_, f⟩)
    (arch m.toChargeScale) (fun box => frost m.toChargeScale box) m.fire

/-- Cloud data (both local cases). -/
structure PriceSystem (ι : Type) extends ValuedScale ι where
  side : ι → Side
  price : ∀ i, fire.Price (t i)

abbrev PriceSystem.mood := @PriceSystem.toValuedScale

abbrev PriceSystem.arch (b : ChargeScale ι) (side : ι → Side)
    (price : ∀ i, Thermal (b.t i)) : PriceSystem ι :=
  ⟨b.arch, side, price⟩

abbrev PriceSystem.frost [HasFullValueGroup] (b : ChargeScale ι) (box : DenseValueField) (side : ι → Side)
    (price : ∀ i, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ (b.t i)) : PriceSystem ι :=
  ⟨b.frost box, side, price⟩

@[elab_as_elim]
abbrev PriceSystem.split {motive : PriceSystem ι → Sort*} (C : PriceSystem ι)
    (arch : ∀ b side price, motive (.arch b side price))
    (frost : ∀ [HasFullValueGroup] b box side price, motive (.frost b box side price)) : motive C :=
  ValuedScale.split (motive := fun m => ∀ P, motive ⟨m, C.side, P⟩)
    C.toValuedScale (fun b => arch b C.side) (fun b box => frost b box C.side) C.price

variable (C : PriceSystem ι)

/-- Keeping the prices; reflecting hub sides. -/
@[implicit_reducible]
def PriceSystem.opp : PriceSystem ι := { C with side i := (C.side i).flip }

@[simp] lemma PriceSystem.opp_opp : C.opp.opp = C := by simp [PriceSystem.opp]

/-- Register (for purposes of the gate world it is tagged with a ValuedScale). -/
structure Safe (m : ValuedScale ι) extends Reg ι

abbrev _root_.OAI.NumberTheory.Transcendence.Schanuel.Presentation.Reg.safe
    (X : Reg ι) (m : ValuedScale ι) : Safe m := ⟨X⟩

variable {m : ValuedScale ι}

instance : CoeFun (Safe m) (fun _ => ι → Type) := ⟨fun X => X.idx⟩
instance : CoeOut (Safe m) (Reg ι) := ⟨Safe.toReg⟩

abbrev Safe.mkOf (m : ValuedScale ι) (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] : Safe m :=
  (Reg.mkOf X).safe m

abbrev Safe.const (m : ValuedScale ι) (X : Type)
    [Fintype X] [DecidableEq X] [Nonempty X] : Safe m :=
  (Reg.const _ X).safe m

abbrev Safe.prod (X Y : Safe m) : Safe m :=
  (X.toReg.prod Y).safe m

abbrev Safe.sum (X Y : Safe m) : Safe m :=
  (X.toReg.sum Y).safe m

end OAI.NumberTheory.Transcendence.PeriodBounds
