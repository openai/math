module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Surgery

/-! # ARuler: actor alignment through an Era angle -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale

open DG Emission Supply PIT Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]

/-- A horizontal year with replacement gears, in the Era setup. -/
structure Dress (f : Starlight) (U : UFrame I) (F : Face) (c : Seal.Mode) where
  gear : ∀ _ : I, f.S.Record → Graded f.B.N Grade
  m : f.records I

namespace Dress

variable {f : Starlight} {U : UFrame I} {F : Face} {c : Seal.Mode}
  (d d' : Dress f U F c)

abbrev plain (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode) :
    Dress f U F c :=
  ⟨fun _ => f.gear,m⟩

abbrev y := Patchwork.replace (f.years I) d.gear
abbrev M := d.y.machine d.m
abbrev O := Objective.bare d.y U F d.m c

def Age : Prop :=
  ∃ p s v, d.y.Age U p s v F d.m

abbrev rowIso (b : d.O.fol.Bound) (x : d.O.Seed) (p : d.O.Token)
    (h : d.O.fol.roll.live x p) :=
  (f.setting U).plan.totalIso _ ((f.setting U).ok (Folio.wire b x p h))

/-- StarFinder prescription. -/
@[implicit_reducible]
def liner (b : d.O.fol.Bound) : d.O.fol.Liner (f.setting U) where
  bound := b
  view := .id _
  mask _ := ()
  row x p h := (d.rowIso b x p h).hom

abbrev gauge : d.O.fol.studio.Gauge F.cone c (Heart.step U (f.setting U).H) :=
  ⟨.id _,Heart.coin _⟩

variable (e : Pair.Illum.Spool f U)

abbrev tassel := (f.binding I).tassel e.step e.z

@[implicit_reducible]
def prompt (b : d.O.fol.Bound) (r : d.gauge.Ready) :
    d.O.fol.Prompt F.cone c (f.A U) :=
  ⟨f.setting U,d.liner b,Heart.coin _,r,tassel e⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A camera analogue for the mixed year. -/
structure Shot (r : d.gauge.Ready) where
  bound : d.O.fol.Bound
  showpiece : Performance d.O.venue.C (f.A U)
  cue : (d.prompt e bound r).Cue showpiece.action
  plays : cue.Plays
  jitter : cue.Jitter
  billboard : ∃ p, (d.prompt e bound r).Billboard p showpiece

variable {e}

abbrev legacy {m : f.records I} (g : StarFinder f U F m c) (k : Camera e g.focus) :
    (plain f U F m c).Shot e g.ready :=
  ⟨g.bound,k.showpiece,k.cue,k.plays,k.jitter,k.billboard⟩

variable {d} in
abbrev Shot.pan {r : d.gauge.Ready} (k : d.Shot e r) :
    Pan d.O.fol F.cone c (tassel e) :=
  ⟨d.liner k.bound,Heart.coin _,r,k.showpiece,k.cue⟩

open _root_.CategoryTheory

structure Span where
  incl : Hedge.Includes (M := d.M) (R := d'.M.R) d.O.fol.hedge d'.O.fol.hedge
  φ : d.O.venue.C ⟶ d'.O.venue.C
  shows : d.O.scene.Runs c d'.O.venue.P.price 1 φ
  ferry : d.O.gen.post φ.h ≅ d'.O.gen.pre (incl.seeds F.plainHead.eff)

variable {d d'}

abbrev Span.J (a : d.Span d') := a.incl.seeds F.plainHead.eff

variable {r : d.gauge.Ready} {r' : d'.gauge.Ready}

structure Salary (a : d.Span d') (k : d.Shot e r) (k' : d'.Shot e r') where
  move : k.showpiece.action.Move k'.showpiece.action (acFunctor a.φ.h)
  copy : Copy (M := d.M) (R := d'.M.R)
    k.pan k'.pan a.incl (.id _) a.φ a.ferry move
  agree (p p') (σ : AT ((acFunctor a.φ.h).seq (d'.gauge.Γ p')) (d.gauge.Γ p))
    (x) :
    d.O.fol.roll.live x p →
    d'.O.fol.roll.live (a.J.obj x) p' →
    ∀ z, Agree move (k.cue.mod p) (k'.cue.mod p') σ (d.O.gen.obj x) z

variable (d)

structure Paid : Prop where
  frame : Nonempty d.gauge.Ready
  shoot (e : _) (r : _) : Nonempty (d.Shot e r)
  legitimate {e : _} {r : _} (k : d.Shot e r) : k.pan.Ready

end Dress

structure Theater (f : Starlight) (U : UFrame I) (F : Face) (c : Seal.Mode) : Prop where
  paid {d : Dress f U F c} : d.Age → d.Paid
  salary {d d' : Dress f U F c} : d.Age → d'.Age →
    ∀ (a : d.Span d') {e r r'} (k : d.Shot e r) (k' : d'.Shot e r'),
    Nonempty (Dress.Salary a k k')

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
