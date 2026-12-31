module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Pair cuts of a realization: saturation

Especially useful on constant (in the active axis) predicates,
when the cut is clear.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)

/-- (Purported) saturation of the pair cut. -/
def sat₂ (p : (T.prod J).pred (X ⊗ₒ Y)) :=
  ((e.F.bundle X).tensor (e.F.bundle Y)).sat (e.cut₂ p)

@[simp] theorem sat₂_top : e.sat₂ (X := X) (Y := Y) ⊤ = ⊤ := by
  rw [sat₂, e.cut₂_top, Bundle.sat_top]

@[simp] theorem sat₂_bot : e.sat₂ (X := X) (Y := Y) ⊥ = ⊥ := by
  rw [sat₂, e.cut₂_bot, Bundle.sat_bot]

variable [e.Valid]

theorem neutral_pair (X Y : B.R.N) : ((e.F.bundle X).tensor (e.F.bundle Y)).Neutral :=
  (e.neutral_bundle X).tensor (e.neutral_bundle Y)

variable [ActiveAPI] [B.Valid] [T.Valid] {p q : (T.prod J).pred (X ⊗ₒ Y)}

theorem rational₂ (hp : (T.const y).mem p) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).Rational (e.cut₂ p) :=
  ((e.clear₂_iff _).mpr hp).asRat

theorem neutral_sat₂ (hp : (T.const y).mem p) : NeutralObj (e.sat₂ p).obj :=
  ((e.clear₂_iff _).mpr hp).sat_neutral (e.neutral_pair X Y)

theorem fiber_sat₂ (hp : (T.const y).mem p) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).fiber (e.sat₂ p) = e.cut₂ p :=
  (e.rational₂ hp).fiber_sat

theorem rk_sat₂ (hp : (T.const y).mem p) : e.R.rk (e.sat₂ p).obj = rk p :=
  (e.rational₂ hp).rk_at_sat.trans (e.rk_cut₂ p)

theorem sat₂_le_sat₂ (hp : (T.const y).mem p) (hq : (T.const y).mem q) :
    e.sat₂ p ≤ e.sat₂ q ↔ p ≤ q :=
  ((e.rational₂ hp).sat_le_sat (e.rational₂ hq)).trans e.cut₂_le_cut₂

theorem sat₂_inf (hp : (T.const y).mem p) (hq : (T.const y).mem q) :
    e.sat₂ (p ⊓ q) = e.sat₂ p ⊓ e.sat₂ q := by
  rw [sat₂, e.cut₂_inf]
  exact (e.rational₂ hp).sat_inf (e.rational₂ hq)

theorem sat₂_sup (hp : (T.const y).mem p) (hq : (T.const y).mem q) :
    e.sat₂ (p ⊔ q) = e.sat₂ p ⊔ e.sat₂ q := by
  rw [sat₂, e.cut₂_sup]
  exact ((e.clear₂_iff _).mpr hp).sat_sup_clear
    ((e.clear₂_iff _).mpr hq) (e.neutral_pair X Y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
