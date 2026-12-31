module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay.Token
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Toss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Reading the token through the same changes of wires

`Assay.token` is the subobject on the meal used for Wh.
On wave wires it reads passively via `Takes`.
`Skates` (as provided by peering or by a Daywalk) carries tokens.
Thus `Takes.battery` applies to opened comparisons —
and `Takes.passive` when the change itself is passive.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

open Tide Oriel

set_option autoImplicit false

variable [Serre.Available.{0}]
    {F : Face} {w : Qty} {a y : ℚ} {t : XP.Narrow (f.years I)}
    (k : Assay t U F a m y) (live : XP.Live F a w y)

include live

lemma Slate.takes_token (e : Echo U f.W) (hi : f.W.Inert)
    (x : Slate f U m) (h : Swarm (m.station U F) w x.box) :
    x.Takes (k.token x.box) (x.clip (k.token x.box)) :=
  takes_clip e hi _ _ (k.token_sends live h h le_rfl)

lemma Slate.Skates.token
    {p s} (h : Primed U (x := f.years I) p s F m)
    {S : Prop} {x z : Slate f U m} {α : x.Change z}
    (r : Slate.Skates F S w x z α) :
    (x.mealIso z α).hom.push (k.token x.box) = k.token z.box := by
  refine Tide.Route.push k.token ?_ r
  rintro b c u v i ⟨g,eq,_⟩
  obtain ⟨_,cal,_⟩ := h.calories
  obtain ⟨_,fb⟩ := u.floats
  obtain ⟨_,fc⟩ := v.floats
  erw [← eq]
  refine k.token_through live u v ⟨_,fb.valid,cal.mass u fb.valid⟩
    ⟨_,fc.valid,?_⟩ g ?_
  · erw [Length.iso _ i]
    exact cal.mass v fc.valid
  · erw [eq]; exact i.hom_monic

omit live

open _root_.CategoryTheory

section
variable {H : Heart} {Y : Mint H} {X Z : Y.metal.C.Obj} {B C : H.C}
set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] in
private lemma descent (n : Y.Tails)
    (f : Mor (C := Y.metal.C.triCat.ac) X Z)
    (s : IsoA (C := Y.metal.C.triCat.ac) Z (Y.rise B))
    (p : IsoA B C) (u : Sb C)
    (h : Same (f ≫ s.hom ≫ Y.up.map p.hom) (Y.up.map u.incl)) :
    (Y.H0.map f).Monic ∧
    ((Y.H0.map s.hom ≫ₐ (n.settle.app B).hom) ≫ₐ p.hom).push (Y.H0.map f).range = u := by
  obtain ⟨i,e⟩ := h
  let j := (Y.H0.iso (acIso i)).trans (n.settle.app _)
  have eq : Y.H0.map f ≫ₐ (Y.H0.map s.hom ≫ₐ (n.settle.app B).hom) ≫ₐ p.hom =
      j.hom ≫ₐ u.incl := by
    change f ≫ₐ s.hom ≫ₐ Y.rise.map p.hom = _ ≫ₐ Y.rise.map u.incl at e
    apply_fun Y.H0.map at e
    apply_fun (· ≫ₐ (n.settle.app C).hom) at e
    simp only [AF.map_seq, Mor.seq_assoc] at e
    erw [n.settle.natural p.hom, n.settle.natural u.incl] at e
    rw [Mor.seq_assoc]
    exact e.trans (Mor.seq_assoc ..).symm
  constructor
  · apply Mor.Monic.of_seq
    rw [eq]
    exact j.hom_monic.seq u.incl_monic
  · rw [← Mor.range_seq, eq, Mor.range_seq, j.hom_epic.range, Mor.push_top, Sb.range_incl]
end

variable [Db.Law] {c : Seal.Mode} {b : (f.bare U F m c).Scope}
    (x : StarFinder f U F m c) (i : b.Eye)

/-- The Wh reading on an Eye. Taking `RecordsAt` (glimpse of `Wh`)
in the very viewer used for the Eye, the Wh evaluation embeds,
and through the wire this reads as precisely the token.
In particular agrees with the passive reading `u`. -/
lemma StarFinder.records_token
    {B} (d : B ⟶ (f.bare U F m c).seed)
    (r : RecordsAt t U F a m c (f.bare U F m c).root y d x.focus.gauge.Y x.ready.chart i.p)
    (l : XP.Live F a i.w y)
    (h : Swarm (m.station U F) i.w (x.focus.rootSlate i).box)
    {u} (p : (x.focus.rootSlate i).Takes (k.token _) u) :
    ((x.focus.Γ i.p).map d).Monic ∧
    (x.lens.read i).inv.push ((x.focus.Γ i.p).map d).range = (f.see U).sub u := by
  have live : XP.Live F a ((f.bare U F m c).plate i.p).tag.width y := by
    change XP.Live F a (0 + 0 + i.w) y
    rwa [zero_add, zero_add]
  obtain ⟨_,_,same⟩ := r live
  let s := x.ready.step _ i.p i.live
  have q := descent x.ready.tails ((x.focus.gauge.atEye i.p).map d)
    (acIso s) (Assay.plate (k.ok h)) _ (same _ (k.forms h))
  refine ⟨q.1,q.2.trans ?_⟩
  erw [← k.token_eq (k.ok h), ← p]
  erw [← Mor.seq_push, (x.focus.rootSlate i).solo.hom_inv, Mor.aid_push]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
