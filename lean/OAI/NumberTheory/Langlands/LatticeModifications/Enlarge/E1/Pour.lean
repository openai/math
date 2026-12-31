module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Strict
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Operands
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit

/-!
# E1 delivery: literal priced comparison at an operand
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

set_option autoImplicit false

open _root_.CategoryTheory DG
open scoped Ac

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Pair Probe Tramline Illum Exchange.Borealis PIT Supply FullTest Lab

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {spool : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : Qty → Prop}

abbrev port (_ : Bare spool F m c wide) : Bonus.Port f.K (f.S.theme I) :=
  ⟨f.years I,U,F,m⟩

variable {x : Bare spool F m c wide}
variable {e : (port x).Extension} {z : (port x).Sibling c e}
variable {π : (I → Tokens) → Prop} {s : ℕ → ℕ}
variable {st : Stamp (studio (port x) π)} {p : Posted st (orthant F) c x.O.venue z.seeds}
variable {a : Arrival (F.degrees s) p} {k : ℕ} {g : Boarding x k}

structure Applicable (a : Arrival (F.degrees s) p) (g : Boarding x k) : Prop where
  coax : Coax.Receipt (port x) π s g.t.ruler
  facets : ∃ K b, Facets k K b ∧ g.p.budget = b g.p.top ∧ SharpGrid K 0 g.p.step g.p.top g.z
  closed : g.t.s.route (pt g.z) ∈ (orthant F).ctube
  redeem : a.endpoint.room.P.Redeems (g.t.s.route (pt g.z)) g.fee

theorem Applicable.im_pos (h : Applicable a g) : 0 < g.z.im := by
  obtain ⟨_, _, f, -, d⟩ := h.facets
  exact lt_of_lt_of_le (mul_pos f.pos (by exact_mod_cast d.step)) d.high

theorem Applicable.interior (c : Coax.Receipt (port x) π s g.t.ruler)
    {K b} (f : Facets k K b) (e : g.p.budget = b g.p.top)
    (d : SharpGrid K 0 g.p.step g.p.top g.z) (i : g.fee ∈ (orthant F).tube)
    (r : g.fee = g.t.s.route (pt g.z)) : Applicable a g :=
  ⟨c, ⟨_, _, f, e, d⟩, by rw [← r]; exact (orthant F).tube_subset_ctube i,
    ⟨i, congrArg _ r.symm⟩⟩

abbrev Applicable.pencil (h : Applicable a g) : a.endpoint.test.Pencil (one k) g.t.s :=
  h.coax.issue g.t.calibr

structure Savor (h : Applicable a g) : Prop where
  priced : a.endpoint.Priced h.pencil g.p g.fee
  display [CanvasLaw] : (a.endpoint.room.P.price g.fee).Display
    (a.a.Y.metal.tariff a.a.good.metal (one k) (pt g.z)) (a.w.flame h.pencil).h

set_option backward.isDefEq.respectTransparency.types false in
/-- Reading for a boarding at the given arrival, along the given posting.
Compares the entire pencil, including the chosen pin + frame. -/
structure Pour (h : Applicable a g) extends Savor h where
  reading : Reading x a.endpoint g.t h.pencil
  frame (i t l) :
    ((reading.read t).app ((port x).earned c i)).hom ≫ₐ
        (a.frame i (h.pencil.f.obj t) l).hom =
      a.endpoint.loc.map (x.focus.ready.snap ((port x).key i) (g.t.pencil.f.obj t) l).hom

variable {h : Applicable a g}

abbrev Pour.spyglass (r : Pour h) := r.reading.spyglass g

theorem Pour.good (r : Pour h) : r.spyglass.Good :=
  r.reading.good g r.priced

variable (x π s p)

/-- Comparison available at all appointments and applicable boardings. -/
def Pours : Prop :=
  ∀ (a : Arrival (F.degrees s) p) {k} (g : Boarding x k) (h : Applicable a g), Nonempty (Pour h)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
