module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.SatPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Saturation of (pair) cuts and arrows
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Realization

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] (e : T.Realization J)

/-- Coherent functor on base wires. -/
abbrev wet := e.F.seq e.R.objT

theorem wet_mul (X Y) : (e.wet.mul X Y).hom = (e.F.mul X Y).hom :=
  Mor.aid_seq _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Realization

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)

variable [ActiveAPI] [B.Valid] [T.Valid] [e.Valid]

theorem sat_map (f : Mor X Y) {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    (e.F.bundle Y).sat (e.cut ((T.prod J).map f p)) =
      (e.wet.map f).push ((e.F.bundle X).sat (e.cut p)) := by
  rw [e.cut_map]
  exact ((e.clear_iff _).mpr hp).sat_push_clear (e.neutral_bundle _) (e.neutral_bundle _) _

theorem sat_pre (f : Mor X Y) {q : (T.prod J).pred Y} (hq : (T.const y).mem q) :
    (e.F.bundle X).sat (e.cut ((T.prod J).pre f q)) =
      (e.wet.map f).pull ((e.F.bundle Y).sat (e.cut q)) := by
  rw [e.cut_pre]
  exact ((e.clear_iff _).mpr hq).asRat.sat_pull (e.F.bundle X) (e.wet.map f)

variable {p : (T.prod J).pred (X ⊗ₒ Y)}

theorem sat₂_eq (hp : (T.const y).mem p) :
    e.sat₂ p = (e.wet.mul X Y).hom.pull ((e.F.bundle (X ⊗ₒ Y)).sat (e.cut p)) := by
  rw [sat₂, Realization.cut₂, e.mul_hom, e.wet_mul]
  exact ((e.clear_iff _).mpr hp).asRat.sat_pull ..

theorem push_sat₂ (hp : (T.const y).mem p) :
    (e.wet.mul X Y).hom.push (e.sat₂ p) = (e.F.bundle (X ⊗ₒ Y)).sat (e.cut p) := by
  rw [e.sat₂_eq hp, (e.wet.mul X Y).hom_epic.push_pull]

variable {X' Y' : B.R.N} {q : (T.prod J).pred (X' ⊗ₒ Y')}

section
variable {f : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')}
    {g : Mor (e.wet X ⊗ₒ e.wet Y) (e.wet X' ⊗ₒ e.wet Y')}
    (h : g ≫ₐ (e.wet.mul X' Y').hom = (e.wet.mul X Y).hom ≫ₐ e.wet.map f)
include h

theorem sat₂_map (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).map f p) = g.push (e.sat₂ p) := by
  apply (e.wet.mul X' Y').hom_monic.push_injective
  rw [e.push_sat₂ ((T.const y).map _ hp), e.sat_map f hp, ← Mor.seq_push, h,
    Mor.seq_push, e.push_sat₂ hp]

theorem sat₂_pre (hq : (T.const y).mem q) :
    e.sat₂ ((T.prod J).pre f q) = g.pull (e.sat₂ q) := by
  rw [e.sat₂_eq ((T.const y).pre _ hq), e.sat_pre f hq, ← Mor.seq_pull, ← h,
    Mor.seq_pull, e.sat₂_eq hq]

end

theorem sat₂_map_wl (f : Mor Y Y') (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).map (X ◁ₐ f) p) =
      (e.wet X ◁ₐ e.wet.map f).push (e.sat₂ p) :=
  e.sat₂_map (e.wet.mul_nat_left X f) hp

theorem sat₂_map_wr (f : Mor X X') (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).map (f ▷ₐ Y) p) =
      (e.wet.map f ▷ₐ e.wet Y).push (e.sat₂ p) :=
  e.sat₂_map (e.wet.mul_nat_right f Y) hp

theorem sat₂_pre_wl (f : Mor Y' Y) (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).pre (X ◁ₐ f) p) =
      (e.wet X ◁ₐ e.wet.map f).pull (e.sat₂ p) :=
  e.sat₂_pre (e.wet.mul_nat_left X f) hp

theorem sat₂_pre_wr (f : Mor X' X) (hp : (T.const y).mem p) :
    e.sat₂ ((T.prod J).pre (f ▷ₐ Y) p) =
      (e.wet.map f ▷ₐ e.wet Y).pull (e.sat₂ p) :=
  e.sat₂_pre (e.wet.mul_nat_right f Y) hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
