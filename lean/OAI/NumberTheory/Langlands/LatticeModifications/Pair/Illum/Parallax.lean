module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Declination
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox

/-! Parallax: how to see explicit spectators on frames, even when not themselves installed -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG Objective.Scope Camera
variable {I J : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
local notation "O" => f.bare U F m c
variable (g : StarFinder f U F m c) {e : Spool f U} (k : Mount e g.focus)
variable (op : (f.bare U F m c).all.Open)

namespace StarFinder

omit [Db.Law] in
lemma open_all {a : (f.bare U F m c).Scope} (i : a.Eye) : (O).all.Open :=
  ⟨⟨_,_,(widen a.top i).ok⟩,fun _ _ => trivial⟩

abbrev cast : AF (Pocket e.toEcho.d (f.zone U)) (O).C.ac :=
  (k.setup g.lens op).stage.cast

lemma cast_passive {x y : f.A U} (q : Mor x y) :
    (g.cast k op).map ((Pocket.passive e.toEcho.d (f.zone U)).map q) = k.world.map q :=
  Periscope.lift_passive (k.setup g.lens op).ok.static (k.setup g.lens op).ok.detects q

variable {b : J → f.A U} (s : f.Substitution U b) (u : s.Plug e)

abbrev pin (j) : IsoA (k.world (b j)) (k.world (f.via U (s.t j))) :=
  (g.cast k op).iso (s.turn e u j)

lemma pin_natural {j l} (q : Mor (b j) (b l)) :
    k.world.map q ≫ₐ (g.pin k op s u l).hom =
      (g.pin k op s u j).hom ≫ₐ k.world.map (s.twist q) := by
  rw [← g.cast_passive k op, ← g.cast_passive k op]
  have h := congrArg (g.cast k op).map (s.natural e u q)
  rw [AF.map_seq, AF.map_seq] at h
  exact h

lemma pin_reads {a : (f.bare U F m c).Scope} (i : a.Eye) (j) :
    (k.read g.lens i.p i.live (b j)).hom ≫ₐ (g.focus.Γ i.p).map (g.pin k op s u j).hom =
      e.toEcho.A.wl (g.lens.wire i) (s.pulse e u j) ≫ₐ
        (k.read g.lens i.p i.live (f.via U (s.t j))).hom :=
  (((k.setup g.lens op).stage.read (widen a.top i)).natural (s.turn e u j).hom).symm

def pinhole (j) :
    IsoA (k.world (b j)) ((O).gen.obj (install (O) (s.t j))) :=
  (g.pin k op s u j).trans (k.anchor (s.t j))

set_option backward.isDefEq.respectTransparency.types false in
/-- Simultaneous formula: arbitrary finite spectator panels admit a common substitution
(`Starlight.substitution`); any peel works (`Plug`), even one explicit at every component
using any spare seed-bank (`reserve`, `line_eq`). Thus all spectators can be seen through
frames (`installed`), not just those explicitly added as installable wires. Changing viewers
by natural iso just postcomposes both sides by the iso at that vertex. -/
lemma parallax {a : (f.bare U F m c).Scope} (i : a.Eye) (j) :
    (k.read g.lens i.p i.live (b j)).hom ≫ₐ (g.focus.Γ i.p).map (g.pinhole k op s u j).hom =
      e.toEcho.A.wl (g.lens.wire i) (s.pulse e u j) ≫ₐ (g.installed i (s.t j)).hom := by
  rw [pinhole,IsoA.trans_hom,AF.map_seq,← Mor.seq_assoc, g.pin_reads k op s u i,
    Mor.seq_assoc,g.install_read i]

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
