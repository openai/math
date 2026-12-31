module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.RibReel
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Literal repacking of a wire

Moving to a Pearl for a literal reading. A yearwise permutation
(`Rib`) acts passively on wires by just that repacking each year.
If these are waves with the same widths, this is a Daywalk.

Thus our width-change readings include this case of a **literal**
reading: the changes of wire in `ReadThrough.at_pearls` can be via
such moves when we have such an endpoint. Here we don't even need
an opening battery; kernel equality already holds passively
(`ReadThrough.passive`). Likewise for any `Takes` readings.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Hold Tide Filter

set_option autoImplicit false

variable [Serre.Available.{0}]

section
variable (a b : Slate f U m) (r : Rib a.box b.box)

def Slate.repacked : IsoA a.full b.full :=
  (f.via_iso U (f.spool U (x := a.tray) (y := b.tray) fun i => ((f.press m).reel i (r i)).hom)
    (.of_forall fun i => ((f.press m).reel i (r i)).hom_isIso)).iso

lemma Daywalk.repack {F : Face} {w y z}
    (x : Wave _ U m F a.box w y 1)
    (h : Wave _ U m F b.box w z 1)
    (same : z =ᶠ[U.f] y) :
    Daywalk F w y a b ((f.see U).iso (a.repacked b r)) := by
  refine .edge ⟨_,x⟩ ⟨_,h⟩ ⟨⟨_,_,x,h,same.le,same.symm.le⟩, r.band, ?_⟩
  change f.hum U _ = (f.see U).map ((f.via U).map _)
  rw [Starlight.hum_pas]
  congr 1
  funext i
  exact (f.press m).fire_eq_reel i (r i)
end

lemma ReadThrough.passive
    {e : Echo U f.W} {X X' Y Y' : f.A U}
    {g : IsoA X X'} {h : IsoA Y Y'}
    {p : Sb (X ⊗ₒ Y)} {q : Sb (X' ⊗ₒ Y')}
    (r : ReadThrough e ((f.see U).iso g) ((f.see U).iso h) p q) :
    (g.hom ⊗ₐ h.hom).push p = q := by
  have s := f.scales_see U
  apply s.faithful_one.sub_injective
  obtain ⟨_,x,y⟩ := r
  erw [← y, ← x, AF.iso_hom, AF.iso_hom, e.A.wr_passive, e.A.wl_passive,
    ← Mor.seq_push, ← AF.map_seq, ← tMap_seq, Mor.aid_seq, Mor.seq_aid,
    s.exact.sub_push]
  rfl

lemma Slate.Takes.passive {a b : Slate f U m} {k l p q}
    (x : a.Takes k p) (y : b.Takes l q)
    {g : IsoA a.full b.full}
    (r : (a.mealIso b ((f.see U).iso g)).hom.push k = l) :
    g.hom.push p = q := by
  have s := f.scales_see U
  apply s.faithful_one.sub_injective
  apply b.solo.hom_monic.push_injective
  rw [s.exact.sub_push,y, ← r, ← x, ← Mor.seq_push, ← Mor.seq_push]
  simp [mealIso]

section
variable [Db.Law] {F : Face} {c : Seal.Mode} {a : (f.bare U F m c).Scope}

/-- The literal case. No change of word: a single packet
permutation (may include isos of auxiliaries). -/
structure Literal (i : a.Eye) where
  endpoint : Pearl f U m F
  fare : endpoint.fare = i.w
  year : endpoint.year =ᶠ[U.f] (f.bare U F m c).year i.p
  rib : Rib ((f.bare U F m c).plate i.p).box endpoint.slate.box

variable {i : a.Eye} {p : (f.years I).Buttons} {s : ℕ → ℕ}
    (x : StarFinder f U F m c) (L : Literal i)

abbrev Literal.wire : IsoA (x.lens.wire i) L.endpoint.slate.full :=
  (x.focus.rootSlate i).repacked _ L.rib

def Literal.sound (h : Primed U p s F m) : Sounding x i where
  endpoint := L.endpoint
  path := (f.see U).iso (L.wire x)
  fare := L.fare
  year := L.year
  walk := Daywalk.repack _ _ _ (x.focus.wave h.staff i i.ok.live)
    (by rw [← L.fare]; exact L.endpoint.wave)
    L.year
end

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
