module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Pairing
public import OAI.NumberTheory.Langlands.LatticeModifications.Observer
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.Rotation
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint

/-!
# Outlook at a plot and route geometry for a pairing

These are the geometry receipts of a pairing: geometry relative to
the chamber widths (weak), plus the aligned saddle in case of full
clearance. In particular, ramps and mixed prices are on precisely the
counter pair of the head; the geometry is able to sell with the pair
width paint of the site, as well as marshal both unilateral fee
directions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Peak PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace Plot

variable (q : Plot P)

abbrev e : Eagle P.s q.Ω :=
  q.σ.eagle q.H.k

abbrev crate (d : Bool) :=
  q.T.path.crate (P.t.sched.paint (P.side d))

structure Outlook : Prop where
  sound : q.σ.Sound
  revered : q.σ.Revered
  packed (d) (X) : (q.crate d X).Packed
  shows (d) (X) : P.feather.Shows (q.crate d X)

lemma Approved.outlook [Bunker.EstateAPI l.ground] {q : Plot P}
    {c g} (a : q.Approved c g) (hp : P.Good)
    (g₁ : g.Reigns) (g₂ : g.Vantage) : q.Outlook where
  sound := g₁.sound a.accept
  revered := g₂ a.accept
  packed d X := q.T.path.packed _ ((a.head.lit hp d).healthy (q.H.ok d X))
  shows d _ := ⟨P.side_sub d, fun x =>
    (P.polar_extend (P.side_sub d) x).trans (P.bleed_paint _ x).symm⟩

end Plot


namespace Pairing

variable (q : Pairing P)

abbrev saddle : Saddle q.m (q.H.counter false q.X) (q.H.counter true q.Y) :=
  q.σ.saddle _ _ (q.crate false q.X) (q.crate true q.Y) q.u q.v

structure Route : Prop where
  outlook : q.Outlook
  feather : P.feather.Good P.rent q.L.overhead
  lanes : q.m.HasLanes
  barometric : q.e.Barometric q.m P.feather q.prices
  ventures_x : q.e.Ventures q.m q.prices (q.H.price false q.X) q.saddle.left false
  ventures_y : q.e.Ventures q.m q.prices (q.H.price true q.Y) q.saddle.right true

variable {q}

lemma route [Bunker.EstateAPI l.ground] (hp : P.Good) (o : q.Outlook) (hw : q.L.Weak) :
    q.Route := by
  have f := hw.feather hp
  refine ⟨o,f,?_,o.sound.barometric q.H.k f q.i,?_,?_⟩
  · have charge (i : P.F) (hi : 0 < qr q.L.overhead i) :
        0 < P.F.extend q.m.overhead i := by
      rw [Face.extend_apply,dite_eq_left i.property]
      exact Rat.cast_pos (K := ℝ) |>.mp hi
    intro k hk
    rw [hp.slots,Spire.slots,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · rw [← hp.slot_x P.i.property]
      refine ⟨(P.i:Col).2, charge P.i' ?_⟩
      change 0 < P.feather.x (qr q.L.overhead)
      rw [q.L.overhead_x hp]
      exact mul_pos (Rat.cast_pos.mpr hw.pos) (hw.left_pos hp)
    · rw [← hp.slot_y P.j.property]
      refine ⟨(P.j:Col).2, charge P.j' ?_⟩
      change 0 < P.feather.y (qr q.L.overhead)
      rw [q.L.overhead_y hp]
      exact mul_pos (Rat.cast_pos.mpr hw.pos) (hw.right_pos hp)
  · exact o.sound.ventures q.H.k _ f (o.packed false q.X).healthy (o.shows ..) q.u
  · exact o.sound.ventures q.H.k _ f (o.packed true q.Y).healthy (o.shows ..) q.v

lemma Route.aligned (r : q.Route) (hp : P.Good) (hw : q.L.Good) {μ} (h : q.L.Full μ) :
    q.saddle.Good q.L.hx q.L.hy q.L.C :=
  r.outlook.sound.saddle_good (C := q.crate false q.X) (D := q.crate true q.Y)
    (h.feather hp hw)
    (r.outlook.packed ..) (r.outlook.packed ..)
    (r.outlook.shows ..) (r.outlook.shows ..) q.u q.v

end Pairing
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
