module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Readback
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Dense
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Posted.Read

import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Reading through postage

Packets in an enlargement give observations of exactly the kind used
for vanishing wages; moreover we have the sparse detection guarantee.
Here the underlying generic viewing data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory _root_.Filter DG Emission Oriel WhFull Wage
open Licence

-- Keep large parameters folded.
set_option backward.isDefEq.lazyProjDelta false

/-- Toolkit sufficient to use sparse detection. -/
class SparseLaw : Prop extends CanvasLaw, Test.RFLaw where
  facets : ∀ n, ∃ K b, Pair.Illum.Facets n K b

variable {ι : Type} [Fintype ι] {U : Studio ι}
  {s : Stamp U} {c : Seal.Mode} {d : ι → ℕ}
  {V : Lab.Venue (Lab.orthant ι)} {g : U.seed.Rep V.C.Obj}

/-- Guarantees on packet supply and validity of the stamped studio,
sufficient for sparse detection. -/
structure Stamp.Supplied (s : Stamp U) (d : ι → ℕ) : Prop where
  valid : ∃ b, s.studio.Valid (Lab.orthant ι) b
  axis : Axis d U.test
  cone : U.test.cone = Lab.orthant ι

variable {p : Posted s (Lab.orthant ι) c V g}

/-- Observing arrows through the enlarged studio. -/
structure Viewer (d : ι → ℕ) (p : Posted s (Lab.orthant ι) c V g) where
  good : s.Good 1
  matchesRaw : s.Matches
  pin : p.Pin
  Y : Mint s.heart
  coins : Y.Good 1
  w : Watch d Y.metal (s.roll.post Y.up) (s.address (Lab.orthant ι) c).P.price
    ((s.studio.stage (Lab.orthant ι)).gen c)

namespace Viewer

variable (a : Viewer d p)

abbrev target := p.reread a.good a.matchesRaw a.pin a.Y a.w

/-- The small viewer observing the same packets (and used to form the
`Reader` for Wage). -/
abbrev source := p.rewind a.target

lemma good_pull : (s.pull a.Y).Good 1 := a.good.pull a.coins

/-- How we'll rewind through this pair of viewers. -/
abbrev iso (t) : a.source.seen t ≅ p.send.h ⋙ a.w.seen t := p.isoSeen a.target t

/-- Our reading frame on the sent generator: use the pin, enlarged frame,
then identify the raw section value there. -/
def pinned (i t) (h : U.roll.live i t) :
    (a.w.seen t).obj (p.send.h.obj (g.obj i)) ≅
      (s.pull a.Y).up.obj (U.roll.obj i t) :=
  (a.w.seen t).mapIso (a.pin.atObj i) ≪≫
    a.w.iso (s.inc.obj i) t (a.good.live h) ≪≫
    a.Y.up.mapIso (a.matchesRaw.iso i t (a.good.live h)).symm

lemma frame (i t) (h : U.roll.live i t) :
    ((a.iso t).app (g.obj i)).symm ≪≫ a.source.iso i t h = a.pinned i t h := by
  erw [p.rewind_iso a.target]
  change ((a.iso t).app _).symm ≪≫ ((a.iso t).app _) ≪≫ _ = _
  erw [Iso.symm_self_id_assoc]
  exact p.reread_iso _ _ _ _ _ _ _ _

lemma detects [SparseLaw] (u : s.Supplied d) {T} (r : RichSet T) :
    a.w.Detects T := by
  obtain ⟨b,h⟩ := u.valid
  exact a.w.detects_rich SparseLaw.facets a.coins.metal
    ⟨⟨_,h.rich⟩,u.axis,u.cone⟩ (h.bench _) r

end Viewer

lemma richSet_of_upper {F : Supply.Face} {S : Test F}
    {qty : S.Packet → Supply.Col → ℚ} (shift) (label : ∀ x, F.pack (qty x) = shift + S.label x)
    {T} (h : ∀ᶠ q in upper F, ∃ x ∈ T, qty x = q ∧ S.rank x = 1) :
    RichSet T := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_map.mp h)
  refine ⟨m - shift, fun _ => 1, fun _ => one_pos, ?_⟩
  intro q hq
  obtain ⟨x,hx,e,r⟩ := hm (m + q • (fun _ => 1)) fun i => by
    simp [hq]
  have l := label x
  rw [e,F.pack_extend] at l
  refine ⟨x,hx,?_,r⟩
  rw [sub_add_eq_add_sub,l,add_sub_cancel_left]

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
