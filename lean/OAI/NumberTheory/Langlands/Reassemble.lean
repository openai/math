module
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flip.FlipBook
import all OAI.NumberTheory.Langlands.BUP.IntegralMatch.IntegerBUP
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.BUP.Gather
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Zee
import OAI.NumberTheory.Langlands.H0Move
import OAI.NumberTheory.Langlands.Price.IntegralDegree

/-! # Taking zeroth cohomology commutes with stacking coins

Comparison on a bulk representative `X`:
* `H0` inverts upper cut inclusion (after loading).
* Also inverts second cut projection.
* The second piece is `Db.unit` of row `H0`; so its `H0`
  after loading is the packet of row `H0`, via `Db.stepUnit`.

Uses the private representative cuts of `BUP.IntegralMatch.IntegerBUP`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace PlayData

lemma auxSquare {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    {x y z w : C} {m n : D} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ w} {k : w ⟶ z}
    {r : F.obj x ⟶ F.obj y} {s : F.obj w ⟶ F.obj z}
    {a : F.obj x ⟶ m} {b : m ⟶ F.obj w} {c : F.obj y ⟶ n} {d : n ⟶ F.obj z} {p : m ⟶ n}
    (hf : F.map f = r) (hg : F.map g = c ≫ d) (hh : F.map h = a ≫ b) (hk : F.map k = s)
    (ha : r ≫ c = a ≫ p) (hd : p ≫ d = b ≫ s) :
    F.map (f ≫ g) = F.map (h ≫ k) := by
  rw [F.map_comp,F.map_comp,hf,hg,hh,hk,← Category.assoc,ha,Category.assoc,hd,Category.assoc]

variable {I : Type} (U : UFrame I) [U.CI] [Serre.Available.{0}] [Db.Law] [BUP.Law]
variable (A : I → Heart)
local notation "S" => fun i => Heart.C (A i)
local notation "Z" => Heart.stepCoin U A
local notation "K" => Db.step U S
local notation "R" => U.ranked S
local notation "b" => Db.stepBend U S

variable (a : ∀ i, (A i).coin.Tails)
local notation "t" => Db.step_match U S
local notation "ab" => Heart.stepTails U A
local notation "at0" => (-1/2 : ℝ)

abbrev vis (i : I) := (A i).coin.metal.C.triCat
abbrev view (i : I) := (A i).coin.H0
abbrev total := (K).cat.triCat

omit [U.CI] [Serre.Available] [BUP.Law] in
lemma ok (a : ∀ i, (A i).coin.Tails) (X : (K).pre.Obj) :
    (R).ok (fun i => view A i ((vis A i).pack (X.1 i))) := by
  obtain ⟨r,h⟩ := ((t).bulk.mp X.2).mass
  exact ⟨r,h.mono fun i hi => ((a i).zeroth.length_le_mass _).trans hi⟩

abbrev pkt (a : ∀ i, (A i).coin.Tails) (X : (K).pre.Obj) :=
  (R).obj _ (ok U A a X)

def play {X X' : (K).pre.Obj} (f : X ⟶ X') :=
  (Z).H0.map ((total U A).packMor ((K).q.h.map f))

lemma play_comp {X X' X'' : (K).pre.Obj} (f : X ⟶ X') (g : X' ⟶ X'') :
    play U A f ≫ₐ play U A g = play U A (f ≫ g) := by
  unfold play
  erw [← AF.map_seq,(K).q.h.map_comp]
  rfl

lemma viaPlay {X X' : (K).pre.Obj} (e : X ≅ X') : (play U A e.hom).IsIso := by
  refine ⟨play U A e.inv,?_,?_⟩
  · rw [play_comp,e.hom_inv_id,play,(K).q.h.map_id]
    exact AF.map_aid ..
  · rw [play_comp,e.inv_hom_id,play,(K).q.h.map_id]
    exact AF.map_aid ..

lemma inc_play (X : (K).pre.Obj) : (play U A ((t).inc at0 X)).IsIso :=
  tails_inc ab ((t).tri at0 X) ((t).cut at0 X).low

lemma proj_play (X : (K).pre.Obj) : (play U A ((t).proj (at0+1) X)).IsIso :=
  tails_proj ab ((t).tri _ X) ((t).cut _ X).high

abbrev module0 (X : (K).pre.Obj) := (t).lower (at0+1) ((t).upper at0 X)

def strike (X : (K).pre.Obj) :
    module0 U A X ≅ (b).lift (pkt U A a X) :=
  ((K).pre_iso_exists (fun i => ((a i).inCore.app _).untri)).choose

def strikeMap (X : (K).pre.Obj) :
    (t).upper at0 X ⟶ (b).lift (pkt U A a X) :=
  (t).proj _ _ ≫ (strike U A a X).hom

lemma strike_iso (X : (K).pre.Obj) : (play U A (strikeMap U A a X)).IsIso := by
  rw [strikeMap, ← play_comp]
  exact (proj_play U A _).seq (viaPlay U A _)

omit [U.CI] [BUP.Law] in
lemma eval_strike (X : (K).pre.Obj) (i) :
    ((K).eval i).h.map (strikeMap U A a X) =
    (A i).coin.metal.price.Hproj at0 (X.1 i) ≫
      ((a i).inCore.app ((vis A i).pack (X.1 i))).hom.untri := by
  have e : ((K).eval i).h.map (strike U A a X).hom =
      ((a i).inCore.app ((vis A i).pack (X.1 i))).hom.untri :=
    ((K).pre_iso_exists (X := module0 U A X) (Y := (b).lift (pkt U A a X))
      (fun i => ((a i).inCore.app _).untri)).choose_spec i
  erw [strikeMap, Functor.map_comp,e,BUP.IntegralMatch.proj,(K).eval_hom]
  rfl

def loop {X X' : (K).pre.Obj} (f : X ⟶ X') (i) :=
  (view A i).map ((vis A i).packMor (((K).eval i).h.map f))

def up {X X' : (K).pre.Obj} (f : X ⟶ X') : (t).upper at0 X ⟶ (t).upper at0 X' :=
  (K).hom (fun i => (A i).coin.metal.price.upperMap at0 (((K).eval i).h.map f))

set_option backward.isDefEq.respectTransparency.types false in
omit [U.CI] [Serre.Available] [BUP.Law] in
lemma up_inc {X X' : (K).pre.Obj} (f : X ⟶ X') :
    up U A f ≫ (t).inc at0 X' = (t).inc at0 X ≫ f := by
  apply (K).pre_hom_ext
  intro i
  simp only [Functor.map_comp,up,BUP.IntegralMatch.inc,BUP.eval_hom]
  exact (A i).coin.metal.price.upperMap_inc ..

omit [U.CI] [BUP.Law] in
lemma up_strike {X X' : (K).pre.Obj} (f : X ⟶ X') :
    up U A f ≫ strikeMap U A a X' =
    strikeMap U A a X ≫ (b).liftMap (pkt U A a X) (pkt U A a X') (loop U A f) := by
  apply (K).pre_hom_ext
  intro i
  exact auxSquare ((K).eval i).h ((K).eval_hom ..) (eval_strike ..) (eval_strike ..)
    ((b).eval_liftMap ..) ((A i).coin.metal.price.Hproj_nat ..).symm
    (congrArg Mor.untri ((a i).inCore.natural ((vis A i).packMor (((K).eval i).h.map f))))

def frame (X : (K).pre.Obj) :
    IsoA ((Z).H0 ((total U A).pack ((K).ob X))) (pkt U A a X) :=
  (inc_play U A X).iso.symm.trans
    ((strike_iso U A a X).iso.trans ((ab).settle.app (pkt U A a X)))

lemma tail_play (x y : (R).cat) (d : ∀ i, Mor (x.rep i) (y.rep i)) :
    play U A ((b).liftMap x y d) ≫ₐ ((ab).settle.app y).hom =
    ((ab).settle.app x).hom ≫ₐ (R).map x y d := by
  have h := (ab).settle.natural ((R).map x y d)
  unfold play
  erw [← (b).bridge_map]
  exact h

lemma flip_play {R₁ R₂ S₁ S₂ : (K).pre.Obj}
    {i : R₁ ⟶ S₁} {j : R₂ ⟶ S₂}
    {x : (play U A i).IsIso} {y : (play U A j).IsIso} {f g} (h : f ≫ j = i ≫ g) :
    Flip x.iso y.iso (play U A f) (play U A g) :=
  (play_comp ..).trans ((congrArg (play U A) h).trans (play_comp ..).symm)

lemma frame_nat {X X' : (K).pre.Obj} (f : X ⟶ X') :
    Flip (frame U A a X) (frame U A a X')
      (play U A f) ((R).map _ _ (loop U A f)) := by
  unfold frame
  exact Flip.next (Flip.turn (flip_play U A (up_inc U A f))) <|
    Flip.next (flip_play U A (up_strike U A a f)) (tail_play ..)

include a in
/-- Comparison on zeroth cohomology (the functor via the stacked
coin is itself a gather of the row-cohomology functors). -/
public lemma reassemble : ∃ g : (K).Gather R (fun i => (A i).coin.H0),
    g.get = (Heart.stepCoin U A).H0 :=
  ⟨⟨_,ok U A a, frame U A a, frame_nat U A a⟩,rfl⟩

end PlayData

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
