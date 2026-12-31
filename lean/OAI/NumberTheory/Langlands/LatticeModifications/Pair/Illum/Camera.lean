module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding.Tassel
public import OAI.NumberTheory.Langlands.Billboard

/-! # Spectator installation -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

/-- Common stock in a gallery. Apart from ensuring echo compatibility,
we demand the common static conditions on all actors. -/
structure Spool (f : Starlight) (U : UFrame I) extends Echo U f.W where
  z : toEcho.A.Zoom (len _)
  shared : Album.Shared toEcho.d (Echo.zone U f.regionSeed)

variable (e : Spool f U) (g : Focus O)

abbrev Spool.q := e.z.zip
abbrev Starlight.zone (f : Starlight) (U : UFrame I) := Echo.zone U f.regionSeed

/-- The headline prompt. -/
@[instance_reducible]
def sign : O.fol.Prompt O.L O.c (f.A U) :=
  ⟨f.setting U,g.l,Heart.coin _,g.ready,(f.binding I).tassel e.step e.z⟩

/-- A uniform spectator configuration. Independent of scope. -/
structure Camera where
  showpiece : Performance O.venue.C (f.A U)
  cue : (sign e g).Cue showpiece.action
  plays : cue.Plays
  jitter : cue.Jitter
  billboard : ∃ p, (sign e g).Billboard p showpiece


variable {e g}

abbrev Camera.roles (k : Camera e g) (r : Lens g) (a : O.Scope) :
    (r.album a).Roles e.z.act :=
  ⟨k.showpiece.action,fun i => k.cue.mod i.p⟩

/-- Openness, uniformly on the chosen eyes. -/
structure Mount (e : Spool f U) (g : Focus O) extends Camera e g where
  conducts (r : Lens g) (a : O.Scope) : a.Open →
    Album.Open (toCamera.roles r a) e.q e.toEcho.d (f.zone U)

namespace Mount

variable (k : Mount e g) (r : Lens g) {a : O.Scope} (v : a.Open)

@[instance_reducible]
def setup : (r.album a).SetUp e.q e.toEcho.d (f.zone U) :=
  { k.roles r a with shared := e.shared, ok := k.conducts r a v }

abbrev hall := (k.setup r v).hall

end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
