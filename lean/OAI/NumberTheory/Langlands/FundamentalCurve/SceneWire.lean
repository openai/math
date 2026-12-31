module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-! # Some scene calculations -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Vertical
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level} {m : Mode}
    {X Y : B.R.N}

namespace Tower.Screen

variable (S : T.Screen y) (x z : (S.bundle X).Cut)

theorem le_seen : S.see x ≤ S.see z ↔ x ≤ z := S.emb.app_le_app

theorem rk_seen : rk (S.see x) = rk x := S.emb.rk_app x

theorem bot_seen : S.see (⊥ : (S.bundle X).Cut) = ⊥ := S.emb.app_bot

theorem top_seen : S.see (⊤ : (S.bundle X).Cut) = ⊤ := S.emb.app_top

theorem sup_seen : S.see (x ⊔ z) = S.see x ⊔ S.see z := S.emb.app_sup x z

theorem inf_seen : S.see (x ⊓ z) = S.see x ⊓ S.see z := S.emb.app_inf x z

@[expose]
def pairIso (X Y) : IsoA ((S.bundle X).tensor (S.bundle Y)).obj
    (S.bundle (X ⊗ₒ Y)).obj :=
  S.R.obj.iso (S.F.mul X Y)

abbrev pairGen (X Y) : IsoA ((S.bundle X).tensor (S.bundle Y)).gen
    (S.bundle (X ⊗ₒ Y)).gen :=
  Bundle.mapIso _ _ (S.pairIso X Y)

abbrev cf {X Y} (u : Mor X Y) :
    Mor (S.bundle X).obj (S.bundle Y).obj := S.R.obj.map (S.F.map u)
abbrev gf {X Y} (u : Mor X Y) := (S.bundle X).map (S.bundle Y) (S.cf u)

theorem push_seen (u : Mor X Y) : S.see ((S.gf u).push x) = (T.prod ι).map u (S.see x) :=
  S.emb.app_map u x

theorem pull_seen (u : Mor Y X) : S.see ((S.gf u).pull x) = (T.prod ι).pre u (S.see x) :=
  S.emb.app_pre u x

private theorem link (X Y) :
    ((S.F.seq S.R.genT).mul X Y).hom = (S.pairGen X Y).hom := by
  change aid _ ≫ₐ _ = _
  rw [Mor.aid_seq]
  rfl

theorem lcyl_seen (Y) :
    S.see ((S.pairGen Y X).hom.push ((tLeft (S.bundle Y).gen).sub x)) =
      (T.prod ι).ten.lcyl Y (S.see x) := by
  refine Eq.trans (congrArg S.see ?_) (S.emb.app_lcyl Y x)
  refine Eq.trans ?_ (S.R.wireSys.pull_lcyl (S.F.seq S.R.genT) Y x).symm
  rw [link]
  exact congrArg _ (TensorPP.ofCategory_lcyl S.R.G _ x).symm

theorem cyl_seen (Y) :
    S.see ((S.pairGen X Y).hom.push ((tRight (S.bundle Y).gen).sub x)) =
      (T.prod ι).ten.cyl Y (S.see x) := by
  refine Eq.trans (congrArg S.see ?_) (S.emb.app_cyl Y x)
  rw [← link]
  rfl

theorem pair_nat {X' Y'} (f : Mor X X') (g : Mor Y Y') :
    S.cf f ⊗ₐ S.cf g ≫ₐ (S.pairIso X' Y').hom =
      (S.pairIso X Y).hom ≫ₐ S.cf (f ⊗ₐ g) :=
  congrArg S.R.obj.map (S.F.mul_nat f g)

end Tower.Screen

namespace Vertical.Scene.Good

variable {S : Scene y L m} (h : S.Good) (x : (S.bundle X).Cut)
include h

theorem wire_flat (X) : (S.bundle X).Neutral :=
  (h.seat.neutral _).of_iso (S.seat.ciso X).symm

theorem stage_seen : (T.stages fun _ => L).mem (S.see x) :=
  (h.shows _).mp ⟨x,rfl⟩

theorem rat_seen : (S.bundle X).Rational x ↔ T.d y (S.see x) ≠ ⊥ := by
  rw [← h.degree, Bundle.d_ne_bot]

theorem clear_seen [T.ProductLaws] :
    (S.bundle X).Clear x ↔ (T.const y).mem (S.see x) := by
  rw [Bundle.Clear, h.degree, T.d_eq_zero]

end Vertical.Scene.Good
end OAI.NumberTheory.Langlands.FundamentalCurve
