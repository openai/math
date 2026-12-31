module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Mail
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease

/-!
# A posting: credentials for mail addressed to an enlarged studio
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG

variable {ι : Type} {U : Studio ι}

variable (s : Stamp U) (L : Lab ι) (m : Seal.Mode)

abbrev Stamp.address : L.Venue := (s.studio.stage L).sec m

abbrev Stamp.labels : U.seed.Rep (s.address L m).C.Obj :=
  ((s.studio.stage L).gen m).pre s.inc

/-- Certified leg to the enlarged studio. It displays prices (rate 1)
and carries the seed representation to the obvious one, up to iso
of representations. The iso isn't pinned here; we can descend observations
relative to *any* such pin. -/
structure Posted (V : L.Venue) (g : U.seed.Rep V.C.Obj) where
  send : V.C ⟶ (s.address L m).C
  shows ⦃z⦄ : z ∈ L.tube → send.Shows (V.P.price z) ((s.address L m).P.price z) 1
  gen : Nonempty (g.post send.h ≅ s.labels L m)

namespace Posted

variable {s L m} {V : L.Venue} {g : U.seed.Rep V.C.Obj} (p : Posted s L m V g)

abbrev mail : Mail V := ⟨s.address L m, p.send⟩

/-- Optional choice of generating iso. -/
abbrev Pin := g.post p.send.h ≅ s.labels L m

abbrev Pin.atObj {p : Posted s L m V g} (k : p.Pin) (i) :
    p.send.h.obj (g.obj i) ≅ (s.labels L m).obj i :=
  Graph.Rep.isoAt k i

/-- Posted credentials exist as soon as the starting venue is leased
from the small studio and the stamp is good. -/
theorem lease [StampLaw] {b} (a : Licence.Lease U L b m V g) (h : s.Good 1) :
    s.studio.Valid L b ∧ Nonempty (Posted s L m V g) := by
  obtain ⟨v, d⟩ := StampLaw.enlarge h a.1
  obtain ⟨e, t, ⟨i⟩⟩ := a.forward
  refine ⟨v, ⟨⟨e.hom ≫ s.send L m, ?_, ⟨?_⟩⟩⟩⟩
  · intro z hz
    simpa only [one_mul] using! (t hz).trans ((d m).shows hz)
  · exact g.postIso (e.hom.hComp _) ≪≫ Graph.Rep.isoPost i (s.send L m).h ≪≫ (d m).gen.some

end Posted

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
