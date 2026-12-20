/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.SQ.Correction.Wheel
public import OAI.NumberTheory.RankCircuits.Lens.HMass

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

namespace Setup

variable {z : Station} (k : Setup z)

/-! ### Global cuts and local cuts -/

/-- Global cold space: both the B-slot cold space and
the section space at width B.mu. -/
abbrev space := z.X k.B

/-- Section bundle on the global space. -/
abbrev globalSec := z.sec k.B.mu

/-- Raw B-slot bundle on the global space. -/
abbrev sky := z.slot k.B k.B.mu .canon

/-- Stable global cut. -/
abbrev Fixed (Z : k.space.Sub) : Prop := z.ScalarStable k.B k.J Z

/-- Raw bundle under a slot's corrected bundle. -/
abbrev skin (s : Slot) := z.slot s 0 k.coat

/-- Affordable local (= slot) cut. -/
@[trop_unfold] def Paid (s : Slot) (U : (z.X s).Sub) : Prop :=
  k.f.Mod ((k.body s 0).d U)

/-! ### Reading and representation -/

/-- High sensor. -/
abbrev scope (s : Slot) : (k.port s).Sensor (SlotHot z k.B .canon) :=
  k.hi s

/-- Reading a global cut on the screen. -/
def scan (s : Slot) (Z : k.space.Sub) : (k.screen s).Sub :=
  (k.port s).read k.sky (k.scope s) Z

/-- Local-global intersection by agreement of screen readings,
 through `k.f` in the normalized metric. -/
structure Depicts (s : Slot) (Z : k.space.Sub) (U : (z.X s).Sub) : Prop where
  fixed : k.Fixed Z
  paid : k.Paid s U
  gap : k.f.Tiny (((k.scan s Z).delta (k.read s U)).val / k.B.mu)

/-- Screen operation by a vertical matrix. -/
def command (s : Slot) (A : z.mat) : k.screen s ⟶ₕ k.screen s :=
  Hom.block (fun i => k.act s i A)

@[legal] theorem legal_skin : Legal k.skin := by unfold skin; legal
@[legal] theorem legal_scope : Legal k.scope := by unfold scope; legal
@[legal] theorem legal_scan : Legal k.scan := by unfold scan; legal
@[legal] theorem legal_command : Legal k.command := by unfold command; legal

/-- Main transmission data for one slot. -/
structure Carrier (s : Slot) : Prop where
  wheel : ∃ w : Correction.Wheel (k.port s), ∀ d, (w.turn d).hom = k.spin s d
  command_scalar {x : z.k.K} (h : NF.Whole x) {l : Scale} (gl : k.g ≤ l) (lg : l ≤ z.G)
    (M : (k.screen s).Sub)
    (low : ∀ d, l.Tiny (((k.spin s d).image M).leak M)) :
    l.Tiny (((k.command s (z.scalar x)).image M).leak M)

  read_top : k.read s ⊤ = ⊤
  invariant {U} (h : k.Paid s U) {x : z.k.K} (hx : k.W.Mod (z.price (z.scalar x))) :
    (z.ver s (z.scalar x)).image U ⊆ₐ[k.f] U
  read_dim {U} (h : k.Paid s U) :
    (k.read s U).dim.val / k.B.mu =ₐ[k.f.v] (z.rad s).hl s U
  cost_gap {U} (h : k.Paid s U) :
    k.f.Mod (k.cost s U - k.corr.c * (k.read s U).dim)

  scan_top : k.scan s ⊤ = ⊤
  scan_dim {Z} (h : k.Fixed Z) :
    (k.scan s Z).dim.val =ₐ[k.T.v] Z.dim.val * s.nu
  scan_spin {Z} (h : k.Fixed Z) (d) :
    (k.spin s d).image (k.scan s Z) ⊆ₐ[k.T] (k.scan s Z)

  density {Z U} (hu : k.Depicts s Z U) {x y} (c : s.Cell x y) :
    (((z.rad s).dimMass U x y).val =ₐ[k.f.v] (Z.dim.val / k.B.mu) * s.muOn x y) ∧
    (((z.rad s).hlMass s U x y).val =ₐ[k.f.v] (Z.dim.val / k.B.mu) * s.nuOn x y)

end Setup

/-- Main cutwise transfer results (proved separately). -/
class Soundness : Prop extends Passage where
  carrier {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f) : k.Carrier s

end OAI.NumberTheory.RankCircuits.SQ
