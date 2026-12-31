module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.TriCat.Cuff
import OAI.NumberTheory.Langlands.CuffHeart
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tucking a narrower cuff in a gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory TriCat
open scoped Ac

variable {K : Heart}

lemma Mint.Tails.cuff {M : Mint K} (t : M.Tails)
    {X Y : M.metal.C.triCat} {p d : X ⟶ X} {q : X ⟶ Y}
    (c : CuffPair p q d)
    (a : M.metal.price.Ioc (-1/2) (-1/2+1) X) :
    Ac.CuffPair (M.H0.map p) (M.H0.map q) (M.H0.map d) := by
  let U : M.metal.heart := ⟨X, a⟩
  let V : M.metal.heart := ⟨Y, c.chain.ioc a⟩
  have r : Ac.CuffPair (Mor.heart (X := U) (Y := U) p) (Mor.heart (Y := V) q)
      (Mor.heart d) :=
    Cuts.cuffPair_iff.mp c
  exact r.map (t.isEquiv.exact.of_iso Mint.Tails.retract.symm)

namespace Studio.Gauge

variable {ι : Type} {L : Lab ι} {U : Studio ι} {m : Seal.Mode}
    {g : U.Gauge L m K}

local notation "C" => Lab.Venue.C (Scene.sec (U.stage L) m)
local notation "X" => Scene.gen (U.stage L) m

lemma Ready.cuff (t : g.Ready)
    {i : U.seed.Obj} {Y : (C).Obj}
    {p d : ((U.stage L).gen m).obj i ⟶ ((U.stage L).gen m).obj i}
    {q : (X).obj i ⟶ Y}
    (c : CuffPair («C» := (C).triCat) p q d)
    (e) (live : U.roll.live i e) :
    Ac.CuffPair ((g.Γ e).map p) ((g.Γ e).map q) ((g.Γ e).map d) := by
  have ex : DG.Exact (g.atEye e) :=
    g.look.exact.comp (U.test.atPacket _ e).exact
  apply t.tails.cuff (c.map ex)
  let z := g.ink.lift (U.roll.obj i e)
  exact ⟨g.Y.metal.price.high_iso z.2.1 (t.step i e live).symm,
    g.Y.metal.price.low_iso z.2.2 (t.step i e live).symm⟩

lemma Ready.tuck (t : g.Ready)
    {i : U.seed.Obj} {Y : (C).Obj}
    {p : U.seed.edge i i}
    {d : (X).obj i ⟶ (X).obj i}
    {q : (X).obj i ⟶ Y}
    (c : CuffPair («C» := (C).triCat) ((X).map p) q d)
    {r : Y ⟶ (X).obj i} (hr : q ≫ r = d)
    (e) (live : U.roll.live i e)
    (a : AT (AF.id K.C) (AF.id K.C))
    (k : ExactA (a.app _) (g.view.map (U.roll.stroke p e))) :
    ((g.Γ e).map r).Monic ∧
      ((g.Γ e).map r).range = (a.app ((g.Γ e) ((X).obj i))).range := by
  have h : (g.Γ e).map q ≫ₐ (g.Γ e).map r = (g.Γ e).map d :=
    ((g.Γ e).map_seq q r).symm.trans (congrArg (g.Γ e).map hr)
  obtain ⟨m, u⟩ := (t.cuff c e live).kernel h
  have j : ExactA (a.app _) ((g.Γ e).map ((X).map p)) := by
    let s := (t.snap i e live).symm
    refine k.of_iso s s s (a.natural _).symm ?_
    have hz : (g.Γ e).map ((X).map p) ≫ₐ s.inv = s.inv ≫ₐ _ := t.edge p e live live
    apply s.inv_epic.cancel.mp
    rw [s.inv_hom_seq, ← Mor.seq_assoc, ← hz, Mor.seq_assoc, s.inv_hom, Mor.seq_aid]
  exact ⟨m, u.range.trans j.range.symm⟩

end Studio.Gauge

end OAI.NumberTheory.Langlands.LatticeModifications
