module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Find

/-! # Fee under a paid lens -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open Pair Illum Oriel
open DG Lab Emission Supply PIT XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {t : Narrow (f.years I)} {a : ℚ}

local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a


omit [Db.Law] in
lemma ok {O : Objective (f.years I) U F m}
    (b : O.fol.Bound) {slots : O.Scope} (i : slots.Eye) :
    Ok U m (O.plate i.p).box :=
  (f.setting U).ok (Folio.wire b _ _ i.live)

abbrev money {p : Batch ((f.years I).machine m).N} (h : Ok U m p)
    (P : Paint (f.years I) m) :=
  crumb h P (Office.forms _ _)

variable (b : MoonFinder f U F m c t a)
    {right : (f.paid U F m c t a).Scope}

lemma moon (k : right.Eye) :
    (b.focus.col k).range = money (ok b.glass.bound k) (brow t m k.fee) := by
  unfold Focus.col Focus.frame
  erw [(IsoA.hom_epic _).range_seq _]
  rw [← root_fee k]
  exact b.ambientView.room (b.glass.valuable _ _ k.live)


lemma nickel (r : Illum.Lens b.focus) (k : right.Eye) :
    ((f.see U).map (r.ι k)).range = money (ok b.glass.bound k) (brow t m k.fee) := by
  rw [← r.via k, (IsoA.hom_epic _).range_seq, moon]


omit [Serre.Available] [Db.Law] in
private lemma map_cast {C D : Ac.{0}} (F : AF C D) {x y} (e : x = y) :
    F.map (IsoA.ofEq e).hom = (IsoA.ofEq (congrArg (fun x => F x) e)).hom := by
  subst y
  exact F.map_aid _

omit [Db.Law] in
private lemma move {p q : Batch ((f.years I).machine m).N} (h : Ok U m p) (j : Ok U m q)
    (pq : p = q) (e : vault U m h = vault U m j)
    {Z} {g : Mor Z (vault U m h)} {P : Paint (f.years I) m}
    (m : g.range = money h P) :
    (g ≫ₐ (IsoA.ofEq e).hom).range = money j P := by
  subst q
  simpa

lemma nickel_post (r : Illum.Lens b.focus) (k : right.Eye)
    (b₀ : StarFinder f U F m c) {left : (X₀).Scope} (i : left.Eye)
    (pq : ((X₁).plate k.p).box = ((X₀).plate i.p).box)
    (e : b.focus.ambient k = b₀.focus.ambient i) :
    ((f.see U).map (r.ι k ≫ₐ (IsoA.ofEq e).hom)).range =
      money (ok b₀.bound i) (brow t m k.fee) := by
  rw [AF.map_seq, map_cast]
  exact move _ _ pq _ (nickel _ _ k)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
