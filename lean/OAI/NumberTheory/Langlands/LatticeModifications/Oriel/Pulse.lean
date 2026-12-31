module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Resolve
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.MintTest

/-! # Pulse propagation along invertible test maps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab
open scoped Ac

-- Composites
set_option backward.isDefEq.lazyProjDelta false

private lemma toggle {C : Type} [Category C] {X X' Z Z' A B : C}
    {a : X ⟶ A} {a' : X' ⟶ B} {b : Z ⟶ A} {b' : Z' ⟶ B}
    {f : A ⟶ B} (hf : IsIso f)
    (h : Same (a ≫ f) a') (k : Same (b ≫ f) b') :
    Same a b ↔ Same a' b' :=
  ⟨fun e => h.symm.trans ((e.post f).trans k),
    fun e => Same.cancel f (h.trans (e.trans k.symm))⟩

variable {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode}
  {Y : Mint U.heart} (S : U.Sightline L c Y)
  {w : U.seed.Obj} {r : ℝ} {p q : U.test.Packet}

theorem pulse_move (y : Y.Good r)
    {X : ((U.stage L).sec c).C.Obj} (f : X ⟶ ((U.stage L).gen c).obj w)
    {m n : U.heart.C} {a : Mor m (U.roll.obj w p)} {b : Mor n (U.roll.obj w q)}
    (l : U.roll.live w p) (k : U.roll.live w q) (g : p ⟶ q)
    (ig : IsIso (U.test.gen.map g))
    (ma : a.Monic) (mn : Nonempty (Y.up.obj m ≅ Y.up.obj n))
    {u : Mor m n} (sq : u ≫ₐ b = a ≫ₐ U.roll.map w g) :
    Same ((U.seen L c Y p).map f ≫ (S.iso w p l).hom) (Y.up.map a) ↔
    Same ((U.seen L c Y q).map f ≫ (S.iso w q k).hom) (Y.up.map b) := by
  let z := ((U.stage L).gen c).obj w
  let j : U.seen L c Y p ≅ U.seen L c Y q :=
    Functor.isoWhiskerLeft ((U.look Y L c).h ⋙ underlying U.test.T Y.metal.C)
      ((evaluation ..).mapIso (asIso (U.test.gen.map g)))
  have e : (S.iso w p l).hom ≫ Y.up.map (U.roll.map w g) =
      j.hom.app z ≫ (S.iso w q k).hom :=
    ((S.vertex w).naturality g l k).symm
  have hg : IsIso (Y.up.map (U.roll.map w g)) := by
    rw [← (S.iso w p l).inv_hom_id_assoc (Y.up.map (U.roll.map w g)),e]
    infer_instance
  apply toggle hg
  · rw [Category.assoc,e,← Category.assoc]
    exact (Same.of_iso _ _ j f).post _
  · obtain ⟨i⟩ := mn
    let hu := (mint_rectangle y ma sq hg i).iso
    exact ⟨Y.up.mapIso ⟨hu.hom, hu.inv, hu.hom_inv, hu.inv_hom⟩,
      (Y.up.map_comp _ _).symm.trans
        ((congrArg Y.up.map sq.symm).trans (Y.up.map_comp _ _))⟩

include S in
theorem pulse_same_rank (l : U.roll.live w p) (k : U.roll.live w q)
    (ranked : U.test.Ranked)
    (lab : U.test.label p = U.test.label q)
    (rn : U.test.rank p = U.test.rank q) :
    Nonempty (Y.up.obj (U.roll.obj w p) ≅ Y.up.obj (U.roll.obj w q)) :=
  ⟨(S.iso w p l).symm ≪≫ (seenIso ranked lab rn).some.app _ ≪≫ S.iso w q k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
