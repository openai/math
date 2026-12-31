module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue

/-! # Scope of unary observation -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  [Serre.Available.{0}]

/-- Shape of a bare or paid era venue. Always the canonical open wharf:
permanent stamp, ordinary palette station, unrestricted hedge. -/
structure Objective (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) where
  D : Type
  [yaw : AddCommGroup D]
  [stretch : Module ℚ D]
  ι : Type
  head : Heading D ι
  orders : Orders (x.machine m) D
  reader : Reader (x.machine m) D
  c : Seal.Mode

namespace Objective
attribute [instance] yaw stretch

variable {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
variable (O : Objective x U F m)

@[instance_reducible]
def edict : Edict (x.machine m) O.D O.ι where
  toWharf := x.wharf m U F
  toOrders := O.orders
  head := O.head

@[instance_reducible]
def fol : Folio (x.machine m) O.D O.ι where
  edict := O.edict
  reader := O.reader
  hedge := (x.stage U).hedge m F
  stamp := x.scenery.stamp m F

abbrev L := O.head.cone
abbrev scene := O.fol.scene O.L
abbrev venue := O.fol.venue O.L O.c
abbrev C := O.venue.C.triCat


abbrev gen := O.fol.gen O.L O.c

abbrev Seed := O.fol.seeds.Obj

lemma empty : O.fol.hedge.Grown 1 where
  usage := .empty
  width := by
    change Approaches U F (fun _ => (∅ : Tokens).width) 0
    rw [Tokens.width_empty]
    exact .const (fun _ _ => rfl)
  bound := ⟨1, .of_forall fun _ => (Bench.rank_unit _).le⟩

abbrev root : O.Seed := (⟨1,O.empty⟩,0)
abbrev seed : O.C.ac := O.gen.obj O.root

abbrev Token := O.fol.Token
abbrev wt (p : O.Token) := O.fol.studio.test.rank p
abbrev label (p : O.Token) := O.fol.studio.test.label p
abbrev w (p : O.Token) : Qty := p.val.tag.width
abbrev fee (p : O.Token) := p.val.tag.yaw
abbrev plate (p : O.Token) := O.fol.bill.plate O.root p.val

theorem root_live {p : O.Token} (h : O.head.live (O.w p) (O.fee p)) :
    O.fol.roll.live O.root p := by
  change O.head.live (0 + 0 + _) (0 + 0 + _)
  simpa only [zero_add] using h

@[instance_reducible]
def bare (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (c : Seal.Mode) : Objective x U F m where
  D := Idle
  ι := F
  head := F.plainHead
  orders := (x.edict m U F).toOrders
  reader := ((x.stage U).bill F m).reader
  c := c

example (c) : (bare x U F m c).venue = x.venue U c F m := rfl


/-- Selection of widths (and, for paid lenses, fees). We **always** require
live label and token of rank one in addition. -/
structure Scope (O : Objective x U F m) where
  select : Qty → O.D → Prop

abbrev all : O.Scope := ⟨fun _ _ => True⟩

variable {O} (a : O.Scope)

namespace Scope

structure Allows (w : Qty) (c : O.D) : Prop where
  live : O.head.live w c
  sel : a.select w c

@[ext]
structure Eye where
  p : O.Token
  rank : O.wt p = 1
  ok : a.Allows (O.w p) (O.fee p)

/-- Eligibility sufficient for a covering family of bands. -/
structure Open : Prop where
  some : ∃ w c, a.Allows w c
  add {w v c d} : a.Allows w c → O.head.live v d → a.select (w+v) (c+d)

variable {a}
abbrev Eye.w (i : a.Eye) := O.w i.p
abbrev Eye.fee (i : a.Eye) := O.fee i.p
abbrev Eye.live (i : a.Eye) := O.root_live (p := i.p) i.ok.live

instance : Preorder O.Scope :=
  Preorder.lift Allows

abbrev widen {b : O.Scope} (h : a ≤ b) (i : a.Eye) : b.Eye :=
  ⟨i.p,i.rank,h _ _ i.ok⟩

omit [Serre.Available] in
lemma top (a : O.Scope) : a ≤ O.all := fun _ _ g => ⟨g.live,trivial⟩

end Scope

end Objective

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
