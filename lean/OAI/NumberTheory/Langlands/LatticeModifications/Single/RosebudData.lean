module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MoveAPI

/-!
# Enhancing a footprint

A credential on selected wire isomorphisms of an eye lift.
Compare `Pair.Illum.MoveAPI`, especially `Handle.Wires`.
Independent choice of pointing for this credential.
-/

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}

variable {e : Spool f U} {c : Seal.Mode} {F G : Face}
  {m n : f.records I} {u v : Qty → Prop}

variable (x : Bare e F m c u) (y : Bare e G n c v)

/-- Flecks: a selection of wire isomorphisms. -/
abbrev Flecks :=
  ∀ (i : x.Eye) (k : y.Eye),
    IsoA (f.see U (x.hall.wire i)) (f.see U (y.hall.wire k)) → Prop

def Enhanced (g : x.O.venue.C ⟶ y.O.venue.C) (p : Flecks x y) : Prop :=
  ∃ h : IsoA ((Gear.ofMap g).ac x.O.seed) y.O.seed,
    (∀ s, Matinee.Sends ⟨_, h⟩ (x.O.song s) (y.O.song s)) ∧
    ∀ {i j δ}, p i j δ →
      Gear.Draw (x.focus.gaze i.p) ((Gear.ofMap g).seq (y.focus.gaze j.p))
        (f.money U).H0 (x.lens.read i).symm
        (((y.focus.Γ j.p).iso h).trans (y.lens.read j).symm) δ

end OAI.NumberTheory.Langlands.LatticeModifications.Single
