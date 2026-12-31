module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SatPairMap
public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Cylinders and saturation of pair cuts
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)

theorem sat₂_cyl_rat (Y : B.R.N) {p : (T.prod J).pred X}
    (hp : (e.F.bundle X).Rational (e.cut p)) :
    e.sat₂ ((T.prod J).ten.cyl Y p) =
      (tRight (e.wet Y)).sub ((e.F.bundle X).sat (e.cut p)) := by
  rw [sat₂, e.cut₂_cyl, ← Sb.tensor_top, hp.sat_tensor (e.F.bundle Y).rational_top,
    Bundle.sat_top, Sb.tensor_top]
  rfl

theorem sat₂_lcyl_rat (X : B.R.N) {p : (T.prod J).pred Y}
    (hp : (e.F.bundle Y).Rational (e.cut p)) :
    e.sat₂ ((T.prod J).ten.lcyl X p) =
      (tLeft (e.wet X)).sub ((e.F.bundle Y).sat (e.cut p)) := by
  rw [sat₂, e.cut₂_lcyl, ← Sb.top_tensor, (e.F.bundle X).rational_top.sat_tensor hp,
    Bundle.sat_top, Sb.top_tensor]
  rfl

variable [ActiveAPI] [B.Valid] [T.Valid] [e.Valid]

theorem sat₂_cyl (Y : B.R.N) {p : (T.prod J).pred X}
    (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).ten.cyl Y p) =
      (tRight (e.wet Y)).sub ((e.F.bundle X).sat (e.cut p)) :=
  e.sat₂_cyl_rat Y ((e.clear_iff _).mpr hp).asRat

theorem sat₂_lcyl (X : B.R.N) {p : (T.prod J).pred Y}
    (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).ten.lcyl X p) =
      (tLeft (e.wet X)).sub ((e.F.bundle Y).sat (e.cut p)) :=
  e.sat₂_lcyl_rat X ((e.clear_iff _).mpr hp).asRat

theorem sat₂_cyl12 (Z : B.R.N) {p : (T.prod J).pred (X ⊗ₒ Y)}
    (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).ten.cyl12 Z p) =
      (e.wet X ◁ₐ (e.wet.mul Y Z).hom).push
        ((tAssoc _ _ _).hom.push ((tRight (e.wet Z)).sub (e.sat₂ p))) := by
  apply (e.wet.mul X (Y ⊗ₒ Z)).hom_monic.push_injective
  have hc := (T.const y).cyl Z hp
  rw [TensorPP.cyl12, e.push_sat₂ ((T.const y).map _ hc), e.sat_map _ hc,
    ← e.push_sat₂ hc, e.sat₂_cyl Z hp, ← e.push_sat₂ hp]
  rw [(tRight_rightExact (e.wet Z)).sub_push]
  simp only [← Mor.seq_push, Mor.seq_assoc]
  rw [← e.wet.assoc]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
