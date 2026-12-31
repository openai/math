module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.PostalBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp.Quota
public import OAI.NumberTheory.Langlands.DG.Graph.Burgeon
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Profit
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Receipt: stamping licensed presentations

Two elementary steps:
1. preserve sealing credentials, with a posting;
2. thus even on a smaller quota of vertices, if vertices are the same
   before and after stamping, these vertices already resolve,
   and we add arrows only on quota.

Here quota can be arbitrary (we're interested
in policies based on how much width stock a vertex uses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Enlarge
open DG _root_.CategoryTheory Licence

/-! Resolution -/

private lemma growth {G H : Graph} {C : Type} [Category C] [Preadditive C]
    (i : Graph.Map G H)
    (same : ∃ e : G.Obj = H.Obj, i.obj = cast e)
    (q : H.Obj → Prop)
    (edges : ∀ {x y} (a : H.edge (i.obj x) (i.obj y)),
      (∃ b, i.map b = a) ∨ q (i.obj x) ∧ q (i.obj y))
    (X : H.Rep C)
    (small : (X.pre i).Resolves (G.onMap (fun x => q (i.obj x)))) :
    X.Resolves (H.onMap q) := by
  obtain ⟨A,E⟩ := H
  obtain ⟨j,r⟩ := i
  change ∃ e : G.Obj = A, j = cast e at same
  rcases same with ⟨rfl,rfl⟩
  exact Graph.Rep.Resolves.expands (G := G) (E := E) (X := X) (f := r) (q := q) small edges

variable {ι : Type} {U : Studio ι} (s : Stamp U)
  {L : Lab ι} {m : Seal.Mode} {V : L.Venue} {g : U.seed.Rep V.C.Obj}

/-- The enlarged seed representation. -/
abbrev Stamp.inventory (L : Lab ι) (m : Seal.Mode) :
    s.seed.Rep (s.address L m).C.Obj :=
  (s.studio.stage L).gen m

theorem Posted.resolves_quota (same : ∃ e : U.seed.Obj = s.seed.Obj, s.inc.obj = cast e)
    (q : s.seed.Obj → Prop) (p : Posted (s.quota q) L m V g)
    (small : g.Resolves (U.seed.onMap fun x => q (s.inc.obj x))) :
    ((s.quota q).inventory L m).Resolves ((s.quota q).seed.onMap q) := by
  have inj : Function.Injective s.inc.obj := by
    obtain ⟨e,h⟩ := same
    rw [h]
    exact (Equiv.cast e).injective
  apply growth (s.quota q).inc same q
  · exact fun a => s.kept q inj a
  · exact (small.post p.send.h).replace p.gen.some

/-! Sealing -/

open Lab

/-- The larger studio is licensed at this address; there is a posting. -/
structure Receipt [Fintype ι] (d : ι → ℕ) (b : ℕ) (m : Seal.Mode)
    (V : Venue (orthant ι)) (g : U.seed.Rep V.C.Obj) : Prop where
  postage : Nonempty (Posted s (orthant ι) m V g)
  profit : Profit d s.studio b m (s.address (orthant ι) m) (s.inventory (orthant ι) m)

theorem receipt [Fintype ι] [CanvasLaw] [StampLaw] {d : ι → ℕ} {b : ℕ}
    {V : Venue (orthant ι)} {g : U.seed.Rep V.C.Obj}
    (h : Profit d U b m V g)
    (go : s.Good 1) :
    Receipt s d b m V g := by
  obtain ⟨valid,leg⟩ := Posted.lease h.lease go
  exact ⟨leg, Lease.profit ⟨valid,Iso.refl _,Scene.At.refl ..⟩ h.axis h.cone⟩

end Enlarge

end OAI.NumberTheory.Langlands.LatticeModifications
