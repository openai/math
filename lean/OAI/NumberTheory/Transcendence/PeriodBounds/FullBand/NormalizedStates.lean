module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Shear

/-!
# Maxwell API for objects

Mechanical transfers from StateSpace laws. Also normalized comparison rule
via Maxwell symmetry in the macro order.

Credits as usual (including *Arithmetic estimates* and *p-adic Schanuel*).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter LimitStates
open scoped Alphabet

variable [Digit] [StateSpace.MaxwellFacts] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {I J : Type} [Finite I] [Finite J] {P : Type} [Fintype P] [DecidableEq P]

variable [FullBand.Scalars]

namespace BandFamily

lemma Shows.normalizedLow {x y : BandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b)
    (ha : a.RMaxwell) (hb : b.RMaxwell) :
    (x.normalizedLow y).Shows (a ⊓ b) := by
  rw [← (ha.inf hb).dial_eq_self (B.eval_const (-Real.log (Real.sqrt 2)))]
  exact (hx.lowOut hy).dial _

lemma Good.shows_normalizedLow {x y : ComplexBandFamily B t I} (hx : x.Good) (hy : y.Good) :
    (x.normalizedLow y).Shows (x.obj ⊓ y.obj) :=
  hx.shows.normalizedLow hy.shows hx.obj_maxwell.real hy.obj_maxwell.real

lemma Good.normalizedLow {x y : ComplexBandFamily B t I} (hx : x.Good) (hy : y.Good) :
    (x.normalizedLow y).Good :=
  ⟨(hx.shows_normalizedLow hy).live.localized, hx.maxwell.normalizedLow hy.maxwell⟩

end BandFamily

namespace BandFamily

lemma Shows.normalizedHigh {x y : BandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b)
    (ha : a.RMaxwell) (hb : b.RMaxwell) :
    (x.normalizedHigh y).Shows (a ⊔ b) := by
  rw [← (ha.sup hb).dial_eq_self (B.eval_const (Real.log (Real.sqrt 2)))]
  exact (hx.highOut hy).dial _

lemma Good.shows_normalizedHigh {x y : ComplexBandFamily B t I} (hx : x.Good) (hy : y.Good) :
    (x.normalizedHigh y).Shows (x.obj ⊔ y.obj) :=
  hx.shows.normalizedHigh hy.shows hx.obj_maxwell.real hy.obj_maxwell.real

lemma Good.normalizedHigh {x y : ComplexBandFamily B t I} (hx : x.Good) (hy : y.Good) :
    (x.normalizedHigh y).Good :=
  ⟨(hx.shows_normalizedHigh hy).live.localized, hx.maxwell.normalizedHigh hy.maxwell⟩

end BandFamily

end OAI.NumberTheory.Transcendence.PeriodBounds
