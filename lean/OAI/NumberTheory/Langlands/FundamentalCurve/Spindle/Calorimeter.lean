module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CarrierWave

/-!
# Heat interface for stopping
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

section
variable {X : C}

abbrev sectorSleeve {s : Sheet S X} (hs : s.Valid) {n} (e : Fin n ≃ s.ι) : Sleeve S X :=
  ⟨s,_,hs.greedy e⟩

namespace Sleeve

variable (l : Sleeve S X)

/-- Tension rate per unit rank. -/
def cool (Y : M.Sq l.s.slot) := (l.tension Y).toReal / len C X

omit [LengthComplete C] in
lemma cool_nn (Y) : 0 ≤ l.cool Y :=
  div_nonneg ENNReal.toReal_nonneg ((len C).nonneg X)

/-- Width at shifted price per unit rank. -/
def span (Y : M.Sq l.s.slot) (a : ℝ) :=
  (l.F.chainFuel l.s.reg (fun u => l.d Y u + a * rk u)).toReal / len C X

end Sleeve
end

variable (S)

/-- Normalized horizontal heat (central variance, divided by length). -/
structure Calorimeter where
  heat {X} (l : Sleeve S X) : M.Probe l.s.slot → ℝ

variable {S}

structure Calorimeter.Valid (b : Calorimeter S) : Prop where
  lower {X} {l : Sleeve S X} : l.Valid → ∀ x, l.cool (M.square x) ≤ b.heat l x
  upper {X} {l : Sleeve S X} : l.Valid → ∀ p u r x,
    b.heat l (wave p u r x) ≤
      r^4 * (M.a^2 * l.cool (slotSq M p x) - 2*M.a * l.error p x x)
  splice {X Y} {l : Sleeve S X} {t : Sheet S Y} {g : Splice l t} : g.Valid →
    g.trunk.Valid ∧ ∀ x y, b.heat g.trunk (Sum.elim x y) =
      b.heat l x + ∑ i, l.prob i * b.heat (g.branch i) y
  span {X} {l : Sleeve S X} : l.Valid → ∀ Y a, M.PSD Y →
    l.span Y a = l.cool Y + ∑ i, l.prob i * (M.eval (l.slope i) Y + a)^2
  sectors {X} {l : Sleeve S X} : ∀ (h : l.Valid) {n} (e : Fin n ≃ l.s.ι),
    let d := sectorSleeve h.sheet e
    d.Valid ∧ ∀ Y, M.PSD Y → d.cool Y = 0 ∧ ∀ a, d.span Y a ≤ l.span Y a

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
