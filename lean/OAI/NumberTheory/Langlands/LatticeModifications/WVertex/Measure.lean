module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tokens
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Gloss
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Measuring a vanishing record

A step in interpreting
the Exchange statement on width operands also used to read contact.

Here we record, besides the identification of range, the purity
claim at evaluation (even before H⁰). We want both the general
reading by receipts on these packets, and the *same wire* reading
by tokens, that will go along with the contact measurement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open Emission Supply PIT DG _root_.CategoryTheory Pair Pair.Illum Oriel
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section

variable {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {K : Heart}
    (g : U.Gauge L c K) (p : U.test.Packet)
    (Z : (Lab.Venue.C (Scene.sec (U.stage L) c)).Obj)

/-- Full evaluation in `Icc 0 0`, also spelled out in terms of observations. -/
structure Positive : Prop where
  icc : g.Y.metal.price.Icc 0 0 ((g.atEye p).obj Z)
  above : Above (g.Γ p) 0 Z
  below : Below (g.Γ p) 0 Z

private lemma positive (n : g.Y.Tails) {B : K.C}
    (e : (g.atEye p).obj Z ≅ g.Y.up.obj B) : Positive g p Z := by
  have b := n.metal.integral.pure_iHeart (g.Y.lift B)
  let P := g.Y.metal.price
  have z : P.Icc 0 0 ((g.atEye p).obj Z) :=
    ⟨fun _ h => P.high_iso (b.1 h) e.symm, P.low_iso b.2 e.symm⟩
  have t : Exact (g.atEye p) :=
    (DMap.exact _).comp (Strict.exact _)
  exact ⟨z, (n.zeroth.ge_pre t).mpr z.1, (n.zeroth.low_pre t).mpr z.2⟩

end

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
    [Serre.Available.{0}]
    {F : Face} {a z : ℚ} {t : XP.Narrow (f.years I)} (k : Assay t U F a m z)

/-- Passive cut on a wire, for measurement of vanishing.
We have `Slate.takes_token` under qualifications. -/
abbrev token (s : Slate f U m) : Sb s.full :=
  s.clip (k.token s.box)

open Exchange.Borealis

variable [Db.Law] {c : Seal.Mode} {wide : Qty → Prop} {e : Spool f U}
    (Y : Bare e F m c wide) (i : Y.Eye)

local notation "slate" => Y.focus.rootSlate i
local notation "v" => Y.focus.Γ i.p

/-- Measuring at one Eye. Through `Y.lens.read`, the record arrow reads as the
inclusion of the passive subobject `token`, and the full evaluation is pure.
Moreover `records` reads the arrow itself there *at full evaluation*
via receipts (at least one; all valid receipts). -/
structure Measurement {Z} (d : Z ⟶ Y.O.seed) : Prop where
  takes : (slate).Takes (k.token _) (token k slate)
  mono : ((v).map d).Monic
  reads : (Y.lens.read i).inv.push ((v).map d).range = (f.see U).sub (token k slate)
  source : Positive Y.focus.gauge i.p Z
  target : Positive Y.focus.gauge i.p Y.O.seed
  records : RecordsAt t U F a m c Y.O.root z d Y.focus.gauge.Y Y.finder.ready.chart i.p
  live : XP.Live F a (Y.O.plate i.p).tag.width z
  receipt : ∃ r : Receipts ((f.years I).machine m) (Y.O.plate i.p).box, r.Valid U
  -- This *same* seen cut is the wage (M seam); seen wire is the vault.
  wage (ok : Ok U m (slate).box)
      (r : Receipts ((f.years I).machine m) (slate).box) (h : r.Valid U) :
    (f.see U).sub (token k slate) = cut t U F a m z ok r

set_option backward.isDefEq.respectTransparency.types false in
theorem measure (table : EyeYear.Table t U F a m) (hi : f.W.Inert)
    (l : XP.Live F a i.w z) (h : Swarm (m.station U F) i.w (slate).box)
    {Z} {d : Z ⟶ Y.O.seed} (w : Wh t U F a m c c Y.O.root z d) :
    Measurement k Y i d := by
  have live : XP.Live F a (Y.O.plate i.p).tag.width z := by
    change XP.Live F a (0 + 0 + i.w) z
    rwa [zero_add, zero_add]
  have p := Slate.takes_token k l e.toEcho hi slate h
  have n := Y.finder.ready.tails
  have r := table.sees w n.toGood Y.finder.ready.chart i.p
  have read := Y.finder.records_token k i d r l h p
  refine ⟨p, read.1, read.2, ?_, ?_, r, live, ⟨_, k.forms h⟩, ?_⟩
  · obtain ⟨_, _, same⟩ := r live
    obtain ⟨e, _⟩ := same _ (k.forms h)
    exact positive _ _ _ n e
  · exact positive _ _ _ n (Y.finder.ready.step _ i.p i.live)
  · intro ok r hr
    calc
      _ = (slate).solo.inv.push (k.token _) := by
        erw [← p, ← Mor.seq_push, (slate).solo.hom_inv, Mor.aid_push]
      _ = _ := EyeYear.token_quote k l h hr

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
