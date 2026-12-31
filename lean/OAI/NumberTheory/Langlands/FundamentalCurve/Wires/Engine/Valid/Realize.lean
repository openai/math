module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.MeterEngine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Engine realization into a form's meter -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Valid

open ArithmeticIntersections
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {R : Arith} {e : W.Engine R} (he : e.Valid)

include he in
public theorem rank_gen (X : W.C) : R.rank (e.gen X) = W.size X := by
  have h := he.rank (aid X)
  rw [AF.map_aid, Mor.range_aid] at h
  let s : Sb (e.gen X) := ⊤
  have hi := s.incl_monic.isIso (Mor.epic_iff_range.mpr s.range_incl)
  exact (R.rank_iso hi.iso).symm.trans h

variable [KAction W.scalar]

@[expose] public noncomputable def realize (X : W.C) : W.End X →ₐ[k] R.End e.scalar (e.gen X) where
  __ := KEnd.hom.symm.toRingHom.comp ((e.gen.endHom X).comp KEnd.hom.toRingHom)
  commutes' a := by
    apply KEnd.ext
    exact he.scalar a X

@[simp] public lemma hom_realize {X : W.C} (x : W.End X) :
    KEnd.hom (he.realize X x) = e.gen.map (KEnd.hom x) := rfl

public lemma rat_realize {X : W.C} {x : W.End X} (hx : (W.meter X).rat x) :
    ((e.form X).meter e.scalar).rat (he.realize X x) := by
  change (e.form X).pole (e.form X) _ < ⊤
  rw [hom_realize, he.pole hx]
  exact ENNReal.ofReal_lt_top

public lemma height_realize_of_nonneg {X : W.C} {x : W.End X}
    (hx : (W.meter X).rat x) (hn : 0 ≤ W.score.height (KEnd.hom x)) :
    ((e.form X).meter e.scalar).height (he.realize X x) = (W.meter X).height x := by
  change ((e.form X).pole (e.form X) _).toReal / _ = _
  rw [hom_realize, he.pole hx, ENNReal.toReal_ofReal hn, he.rank_gen]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Valid
