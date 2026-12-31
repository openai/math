module

public import OAI.NumberTheory.Langlands.Stock.Synth
public import OAI.NumberTheory.Langlands.TFun.Expansion
public import OAI.NumberTheory.Langlands.Stock.Tight
public import OAI.NumberTheory.Langlands.Stock.RankArmor
public import OAI.NumberTheory.Langlands.Concerto
public import OAI.NumberTheory.Langlands.WireSys.Preamp
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Shine

/-!
# Horizontal amplified uniforms

A `RankDress` on a wire system `S` (active orientation) consists of a
model and a console over the model. For the associated armor, shrink
the central category back to images of original wires. This makes
horizontal-source comparisons easy to rewire (no need to compare
witnesses in two subquotient completions).

Here we hold onto the passive information as well, i.e., which
pack/amplifier embeds the original system. Consequently not only can
we directly realize **the** original subobjects within the armor,
but **every** subobject on the single view can be recovered via a
(hidden-battery) original subobject. Compared to saying just that the
amp realizes `S`, this gives handy functorial tests and makes horizontal
composition/coherence a question purely of the passive wire systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open scoped Ac
open WireSys

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}

structure RankDress (S : WireSys K) (M : PackOn B K) where
  m : S.Model
  console : Stock.Console m.wire M
  tight : console.w.Tight m.wire
  linear : QLinear m.wire.Expansion
  sound : (console.w.pull m.wire.contract).Sound
  prepared : (console.w.pull m.wire.contract).Prepared


namespace RankDress
variable {S : WireSys K} {M : PackOn B K} (d : RankDress S M) {X : K}

abbrev center := d.console.w.pull d.m.wire.contract

@[instance_reducible] def armor : Armor :=
  letI := d.linear
  letI := d.sound
  d.center.armor d.prepared

abbrev expand : TFun K d.armor.B.N := d.m.wire.expand
theorem expand_bijective : Function.Bijective d.expand := d.m.wire.expand_bijective

/-- The active system. -/
abbrev sys := d.console.w.sys.pull d.m.wire

section
variable [Reamp.{0}]

def amp : S.Amplifier M d.sys := d.console.amp.upstream.pre d.m.cut

theorem base (p : S.pred X) : d.amp.base p = d.console.amp.base (d.m.cut p) :=
  d.console.amp.upstream_base (d.m.cut p)

theorem full : d.amp.Full :=
  (d.console.amp.upstream_full d.console.full).pre fun x => d.m.surjective x

theorem dances : d.amp.Dances (.id _) (fun X => d.console.w.ctrl.storage (d.m.wire X)) :=
  ((d.console.amp.pull_spec (Amplifier.onward _ _)).dances d.console.dances).pre _
end

abbrev port := (d.armor.port ()).pull d.expand

theorem cyl (Y) (p : d.sys.pred X) :
    d.port.sys.ten.cyl Y p = d.sys.ten.cyl Y p := by
  exact d.center.sys.toPP.map_aid (X := d.expand (X ⊗ₒ Y)) (d.sys.ten.cyl Y p)

/-- Port system iff active system, by the identity on predicates. -/
def toPort : d.sys.Emb d.port.sys where
  toHom := .id _
  app_cyl Y _ p := (d.cyl Y p).symm
  rk_app _ := rfl

def fromPort : d.port.sys.Emb d.sys where
  toHom := .id _
  app_cyl Y _ p := d.cyl Y p
  rk_app _ := rfl

section
variable [Reamp.{0}]

/-- Same amp with target the armor port. -/
def direct : S.Amplifier M d.port.sys := d.amp.post d.toPort

theorem direct_full : d.direct.Full := fun _ q => d.full q

theorem direct_dances : d.direct.Dances (.id _)
    (fun X => (d.armor.ctrl ()).storage (d.expand X)) where
  support i p := d.dances.support i p
  equiv h _ p := d.dances.equiv h p

/-- Active realization of a passive subobject. -/
def special : S.Spec d.port.sys := d.direct.base.spec

/-- A horizontal view can itself be the input: identity passive step. -/
def shine : Shine M d.special where
  sys := S
  step := (Emb.id S).spec
  amp := d.direct
  path _ := rfl
  ρ := .id _
  dance := d.direct_dances

end

end RankDress
end OAI.NumberTheory.Langlands.LatticeModifications.Couture
