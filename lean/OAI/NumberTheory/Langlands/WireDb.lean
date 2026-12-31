module

public import OAI.NumberTheory.Langlands.Stock.Wired
public import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.SplitExact

/-!
# Wired generators of derived coefficients

If a stock is sound, the active wires are a semisimple heart, so any
additive representation with negative Hom vanishing extends to an
enhanced map out of the coefficient Db. Transformations can likewise
be controlled using the wires.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory DG
open scoped Ac

namespace Stock

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

@[instance_reducible] def unwrap : W.wired ⥤ W.C where
  obj := W.realize.obj
  map := W.realize.map
  map_id := W.realize.map_aid
  map_comp := W.realize.map_seq

instance : W.unwrap.Additive := ⟨W.realize.map_add _ _⟩

instance [W.Sound] : W.unwrap.IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨Y, ⟨i⟩⟩ := W.equivalence.essSurj X
    exact ⟨Y, ⟨⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩⟩⟩⟩

abbrev wires : W.wired ⥤ (Db W.C).Obj :=
  W.unwrap ⋙ Db.up _

end Stock

namespace DG.Control

variable {A B : Type} [SmallCategory A] [SmallCategory B]
    {C D : DGCat.{0}} [Stable D] {j : B ⥤ C.Obj}
    (e : A ⥤ B) [e.IsEquivalence]

private theorem tested {F G : Enh C D}
    (n : ∀ a b, D.NoNeg (F.ob ((e ⋙ j).obj a)) (G.ob ((e ⋙ j).obj b)))
    (a b : B) :
    D.NoNeg (F.ob (j.obj a)) (G.ob (j.obj b)) :=
  (n _ _).of_iso (F.h.mapIso (j.mapIso (e.objObjPreimageIso a)))
    (G.h.mapIso (j.mapIso (e.objObjPreimageIso b)))

theorem reindex_equiv (h : Control C D j) : Control C D (e ⋙ j) where
  noNeg n := h.noNeg (tested e n)
  bijective n := by
    let Q := (Functor.whiskeringLeft A B D.Obj).obj e
    have f {X Y} : Function.Bijective (Q.map (X := X) (Y := Y)) :=
      ⟨Q.map_injective, Q.map_surjective⟩
    exact f.comp (h.bijective (tested e n))
  reflects α t := by
    have : IsIso (((Functor.whiskeringLeft A B D.Obj).obj e).map (onGen j α)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ t
    have := isIso_of_reflects_iso (onGen j α) ((Functor.whiskeringLeft A B D.Obj).obj e)
    exact h.reflects α fun b => inferInstanceAs (IsIso ((onGen j α).app b))

end DG.Control

open Limits in
theorem ShortExactA.tri_of_split {A : Ac.{0}} [Abel A] {X Y Z : A}
    {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p) (hs : p.SplitEpi)
    {D : TriCat.{0}} (F : A ⥤ D) [F.Additive] :
    D.tri (F.map i.cat) (F.map p.cat) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨r, hr, e⟩ := h.left_of_right_split s hs
  have z : s ≫ₐ r = 0 := by
    apply h.monic.cancel.mp
    rw [Mor.zero_seq, Mor.seq_assoc]
    rw [← add_left_inj (s ≫ₐ p ≫ₐ s), ← Mor.seq_add, e, zero_add, ← Mor.seq_assoc,
      hs, Mor.aid_seq, Mor.seq_aid]
  have ip : i.cat ≫ p.cat = 0 := h.exact.seq_eq_zero
  change i.cat ≫ r.cat = 𝟙 _ at hr
  change s.cat ≫ p.cat = 𝟙 _ at hs
  change s.cat ≫ r.cat = 0 at z
  change r.cat ≫ i.cat + p.cat ≫ s.cat = 𝟙 _ at e
  let b : BinaryBicone (F.obj X) (F.obj Z) :=
    ⟨F.obj Y, F.map r.cat, F.map p.cat, F.map i.cat, F.map s.cat,
      by rw [← F.map_comp, hr, F.map_id], by rw [← F.map_comp, ip, F.map_zero],
      by rw [← F.map_comp, z, F.map_zero], by rw [← F.map_comp, hs, F.map_id]⟩
  refine TriCat.tri_of_bilimit (isBinaryBilimitOfTotal b ?_)
  dsimp only [b]
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, e, F.map_id]

namespace Stock

variable [Db.Law] {K : Ac} [Tensor K] {S : Store} (W : Stock K S)
    {D : DGCat.{0}} [Stable D]

theorem noNeg_wires (X Y) :
    (Db W.C).NoNeg (W.wires.obj X) (W.wires.obj Y) :=
  Cuts.noNeg_heart (Db.price W.C).toCuts
    (Db.unit W.C (W.realize X)) (Db.unit W.C (W.realize Y))

variable [W.Sound]

theorem control_wires : Control (Db W.C) D W.wires :=
  (Db.control _ D).reindex_equiv W.unwrap

theorem extend_wires (F : W.wired ⥤ D.Obj) [F.Additive]
    (n : ∀ X Y, D.NoNeg (F.obj X) (F.obj Y)) :
    ∃ G : Enh (Db W.C) D, Nonempty (W.wires ⋙ G.h ≅ F) := by
  let e := W.unwrap.asEquivalence
  have : e.functor.Additive := inferInstanceAs W.unwrap.Additive
  let H := e.inverse ⋙ F
  obtain ⟨G, h⟩ := Db.extend H
    ⟨fun _ _ => n _ _, fun p => p.tri_of_split (Sound.split _ p.epic) (D := D.triCat) H⟩
  refine ⟨G, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso h) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm F ≪≫
    Functor.leftUnitor F⟩⟩

abbrev wearing (X : K) := W.wires.obj (W.on X)

omit [W.Sound] in
theorem wearing_pure (X : K) : (Db.price W.C).Icc 0 0 (W.wearing X) :=
  (Db.integral _).pure_iHeart (Db.unit W.C (W.F X))

theorem wearing_Z (X : K) : (Db.price W.C).Z (W.wearing X) = W.rank X :=
  (Db.up_Z _ _).trans (congrArg _ (W.len_eq X))

omit [Db.Law] in
theorem hit_wire (Y : W.C) :
    ∃ X, Nonempty (W.wearing X ≅ (Db.up _).obj Y) := by
  exact ⟨W.off _, ⟨(Db.up _).mapIso (W.unwrap.objObjPreimageIso Y)⟩⟩

theorem shows_wearing {G : Enh (Db W.C) D} {P : Price D.triCat}
    {r : ℝ} (hr : 0 < r)
    (p : ∀ X, P.Icc 0 0 (G.ob (W.wearing X)))
    (z : ∀ X, P.Z (G.ob (W.wearing X)) = r * W.rank X) :
    (DMap.mk G).Shows (Db.price W.C) P r := by
  refine Db.shows _ hr (fun Y => ?_) (fun Y => ?_) <;>
    obtain ⟨X, ⟨i⟩⟩ := W.hit_wire Y <;>
    let j := G.h.mapIso i ≪≫ (DMap.objMk G _).symm
  · exact ⟨fun _ a => P.high_iso ((p X).1 a) j, P.low_iso (p X).2 j⟩
  · rw [← P.Z_iso j, ← Db.up_Z, ← (Db.price W.C).Z_iso i, W.wearing_Z]
    exact z X

end Stock
end OAI.NumberTheory.Langlands

