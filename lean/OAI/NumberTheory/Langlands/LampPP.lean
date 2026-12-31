module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
public import OAI.NumberTheory.Langlands.LMS.SceneBridge.ScenePack
public import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Lamps represented as a predicate system

Specialize the scene construction to one ungraded system. Here we keep
the additive and lattice structure; cylinders and tensor come next.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

theorem AF.pp_prod {C D : Ac} [Abel D] (F : AF C D)
    {X Y : C} (p : Sb (F X)) (q : Sb (F Y)) :
    F.pp.prod p q = (F.bipIso X Y).inv.push (p.prod q) := by
  change (F.map bip.fst).pull p ⊓ (F.map bip.snd).pull q = (F.bipIso X Y).inv.push _
  rw [← (F.bipIso X Y).pull_eq_push, Sb.prod, Mor.pull_inf, ← Mor.seq_pull, ← Mor.seq_pull,
    F.bipIso_hom_fst, F.bipIso_hom_snd]

namespace ArithmeticIntersections.Linearize

variable {C : Ac.{0}} [Tensor C] [Rows C]

structure LampPP (G : LMS C) [∀ A, LampOK (G A)] where
  P : RankPP C
  cut (A) : Lamp (G A) ≃o P.pred A.obj
  rk_cut {A} (a : Lamp (G A)) : rk (cut A a) = A.dim * rk a
  cut_act {A B} (e : Row.Iso A B) (a) : cut _ (G.lampAct e a) = P.map e.hom (cut _ a)
  cut_sum {A B} (h : Row.Same A B) (a b) :
    cut _ (G.lampSum h a b) = P.prod (cut _ a) (cut _ b)

namespace BuildLampPP

open Arrows Rows.View
open scoped Ac

variable [Rows.Regular C] {A B : Row C}

theorem mapIso (e : A.Iso B) : (self A).mapIso (self B) e.toIsoA = e :=
  Row.Iso.ext (self_map A B _)

private theorem frame_ext {X} {i j : (regular C).Frame X A}
    (h : i.iso.hom = j.iso.hom) : i = j := by
  have := IsoA.ext h
  cases i; cases j
  cases this
  rfl

theorem self_sum (h : A.Same B) : self h.sum = (self A).sum (self B) := by
  apply frame_ext
  change aid _ = bip.map (aid _) (aid _) ≫ₐ ((AF.id C).bipIso ..).inv
  apply bip.ext_out
  · rw [Mor.seq_aid, bip.inl_map_seq, AF.bipIso_inl_inv, Mor.aid_seq]; rfl
  · rw [Mor.seq_aid, bip.inr_map_seq, AF.bipIso_inr_inv, Mor.aid_seq]; rfl

variable {G : LMS C} {S : Scene C} (b : G.SceneBridge (regular C) S) (I : S.Indicators)

def lampIso (A) : Lamp (G A) ≃o Lamp (S.P A.obj) where
  toFun a := ⟨_, (b.isLamp_pack_iff (self A) _).mpr a.isLamp⟩
  invFun x := ⟨(b.pack (self A)).symm x.val, by
    rw [← b.isLamp_pack_iff (self A), OrderIso.apply_symm_apply]
    exact x.isLamp⟩
  left_inv _ := Lamp.ext ((b.pack _).symm_apply_apply _)
  right_inv _ := Lamp.ext ((b.pack _).apply_symm_apply _)
  map_rel_iff' := (b.pack _).le_iff_le

def cut (A) : Lamp (G A) ≃o Sb (I.gen A.obj) :=
  (lampIso b A).trans (I.lamp A.obj).symm

theorem read_cut (a : Lamp (G A)) :
    I.lens.read (cut b I A a) = b.pack (self A) a.val :=
  I.read_symm_lamp (lampIso b A a)

def lampPP [∀ A, LampOK (G A)] (b : G.SceneBridge (regular C) S) (I : S.Indicators) :
    LampPP G where
  P := I.gen.rankPP
  cut := cut b I
  rk_cut a := by rw [← G.rk_lamp_val, ← b.rk_pack (self _), ← read_cut b I, I.rk_read]; rfl
  cut_act {A B} e a := by
    change cut b I B _ = (I.gen.map e.hom).push (cut b I A a)
    apply I.lens.read_injective
    rw [read_cut, I.lens.read_tr e.toIsoA, read_cut, ← b.pack_act, mapIso]
    rfl
  cut_sum {A B} h a c := by
    change cut b I h.sum _ = I.gen.pp.prod _ _
    rw [I.gen.pp_prod]
    apply I.lens.read_injective
    rw [read_cut, I.lens.read_prod, read_cut, read_cut, self_sum h]
    exact b.pack_sum _ _ _ _

theorem nonempty [Scene.IndicatorTheorem] [LMS.SceneTheory]
    (G : LMS C) [G.Cone] [∀ A, LampOK (G A)] : Nonempty (LampPP G) := by
  obtain ⟨S, ⟨b⟩⟩ := LMS.SceneTheory.exists_bridge G (regular C)
  let := b.cone inferInstance
  exact ⟨lampPP b S.indicators⟩

end BuildLampPP
end ArithmeticIntersections.Linearize
end OAI.NumberTheory.Langlands
