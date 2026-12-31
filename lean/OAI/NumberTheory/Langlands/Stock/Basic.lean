module

public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.Mor.Regular
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Coefficient stock

An active coefficient category over the wires in K, with storage control.

This package is used in the rank regime (principally Papers IV–V). The passive wires K
need not themselves be abelian, nor the realization be faithful. Control is required
on all predicates. Soundness asks that positive objects exhaust all lengths and
classify up to isomorphism by that invariant, with all extension data split. It does
not by itself require a metric completion property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

structure Stock (K : Ac.{0}) [Tensor K] (S : Store.{0}) where
  C : Ac.{0}
  [abel : Abel C]
  [meas : Measured C]
  [qlin : QLinear C]
  F : AF K C
  port : Porthole F
  ctrl : port.ten.Controller S

attribute [instance] Stock.abel Stock.meas Stock.qlin

namespace Stock

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

abbrev sys := W.port.sys
abbrev rank := W.port.rank
abbrev A := W.port.active
abbrev stored : Stored S W.A := W.ctrl.stored
abbrev arr (X Y : K) := Mor (W.F X) (W.F Y)

/-- The customary split, dimension-classified situation. -/
class Sound : Prop where
  unit : W.port.W = 1
  avail (r : ℝ) : 0 ≤ r → ∃ X, W.rank X = r
  rich {X Y : W.C} : len W.C X = len W.C Y → Nonempty (IsoA X Y)
  split {X Y : W.C} (f : Mor X Y) : f.Epic → f.SplitEpi

variable [W.Sound]

theorem len_eq (X : K) : len W.C (W.F X) = W.rank X := by
  rw [W.port.len_val, Sound.unit, one_mul]

theorem essSurj : W.F.EssSurj := by
  intro Y
  obtain ⟨X,e⟩ := Sound.avail (W := W) _ ((len _).nonneg Y)
  exact ⟨X, Sound.rich ((W.len_eq X).trans e)⟩

omit [W.Sound] in
theorem rank_nonneg (X : K) : 0 ≤ W.rank X :=
  div_nonneg ((len _).nonneg _) W.port.pos.le

end Stock
end OAI.NumberTheory.Langlands
