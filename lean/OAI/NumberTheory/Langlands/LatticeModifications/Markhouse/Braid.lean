module

public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.WatchSoft
import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Power
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Spill
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spur.IllumSpur
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Bask
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Unified
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank

/-!
# Pencil credentials across a Yearpair

At a permit grid with default dimension, the Sleeve presentation
can accommodate a pencil on **this** stencil and at this dimension;
and any such pencil there can be used too. This gives a hedge at the
price-grid lines used in asking the comparison questions. We can point
to a pencil even in that presentation when we talk about this
price and those line measurements. We don't assert it has the same
monomial arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
open Pair Pair.Illum Supply PIT _root_.CategoryTheory Probe DG

variable {I : Type} [Serre.Available.{0}]

private def spur {σ ι : Type} [Finite σ] {S : Test ι} {svg : Lab.Stencil σ ι}
    {d : σ → ℕ} (p : S.Pencil d svg) (z : σ → ℚ) (i : σ) :
    S.Pencil (one (d i)) (Spur.strip (svg.label z) (svg.dir i)) where
  f := Spur.line d z i ⋙ p.f
  rank _ := p.rank _
  label _ := (p.label _).trans ((Spur.level_label ..).trans (Spur.strip_label ..).symm)
  add := inferInstance
  koszul x j _ hh := by
    cases j
    change S.null (Cube.tot ((koszul _ x () hh ⋙ Spur.line d z i) ⋙ p.f))
    erw [Spur.kos]
    exact p.koszul _ i hh

section
open Bonus Emission FolioSleeve Touchdown Coax

private theorem sleevePencil [Forge.DialLaw]
    {T : Theme I} {K : Ac.{0}} [Tensor K] (P : Port K T) {b s d}
    (h : P.x.Age P.U b s d P.F P.m)
    (sel : Selvedge P b s)
    {lit : ℕ → Bool} {t : Tempo P.U}
    (same : ∀ c ∈ d, c.tempo = t)
    (existsLit : ∃ c ∈ d, lit c.name = true)
    (arm : (FullTest.stock P (tailor t lit)).Arsenal s)
    {v : Qty} (w : P.F.White v)
    (svg : Lab.Stencil Unit P.F) (e : svg.dir () = P.F.pack v) :
    Nonempty ((FullTest.stock P (tailor t lit)).test.Pencil (one (P.F.light s)) svg) := by
  have ok := Illum.Glint.ok P.F h.nonempty w s
  obtain ⟨z,ready,budget⟩ := sleeveWheel h same existsLit ok
  let p := (sel.copy arm (.day ok ready budget)).issue (ready.calibrated h)
  let x := P.F.extend svg.origin
  have k : svg = Spur.strip
      ((Illum.Glint.base P.F v).label (Illum.Glint.park P.F x)) (P.F.pack v) := by
    rw [Illum.Glint.park_label, P.F.pack_extend]
    ext
    · rfl
    exact congrFun e _
  rw [k]
  exact ⟨spur p (Illum.Glint.park P.F x) none⟩
end

open Licence Exchange.Borealis

namespace Paydesk

variable {U : UFrame I} {f : Starlight} {t : Yearpair f U}
  {π : (I → Tokens) → Prop} {s : ℕ → ℕ}
  (D : Paydesk t s π)

abbrev testerS (_ : Paydesk t s π) :=
  (FullTest.stock t.P.right π).test

structure Braid : Prop where
  bench : t.N.venue.P.Bench (t.F.light s)
  fuel : Fuel (t.F.degrees s) D.testerS
  white {v : Qty} : t.F.White v →
    ∀ svg : Lab.Stencil Unit t.F, svg.dir () = t.F.pack v →
    Nonempty (D.testerS.Pencil (one (t.F.light s)) svg)

variable [Db.Law] {e : Spool f U} {wide : Qty → Prop}
    {x : Bare e t.F t.m t.c wide}

variable {D} in
lemma Braid.has_pencil (b : Braid D)
    {r : Tramline.Ray t.F} {A q : ℚ} {k}
    (h : Tramline.Permit x r A q) (l : Tramline.Line x r A q k) :
    Nonempty (D.testerS.Pencil (one (t.F.light s)) l.s) :=
  b.white h.white _ l.dir

def ray {w} (u : t.L.edict.Sunlet w 0) : D.testerS.Packet :=
  ⟨_,D.sun u⟩

variable {D}

theorem Braid.same_line (b : Braid D) {k} (g : Tramline.Boarding x k)
    (p : D.testerS.Pencil (one k) g.t.s)
    (i : g.p.Point) (u : t.L.edict.Sunlet (g.tile i).w 0) :
    Nonempty (D.testerS.gen.obj (D.ray u) ≅
      D.testerS.gen.obj (p.f.obj (ln k (g.p.grade i)))) := by
  obtain ⟨_,r⟩ := b.fuel.rich
  exact r.iso
    ((g.t.pencil.label (pt (g.p.grade i))).trans (p.label _).symm)
    (u.rank.trans (p.rank _).symm)

theorem Braid.display [CanvasLaw] [Test.RFLaw] [PricingAPI] (b : Braid D)
    {d k} (a : Tramline.Ready x d)
    (g : Tramline.Boarding x k) (high : 0 < g.z.im)
    (r : Tramline.Receipt x.focus g.t g.z g.fee)
    (p : D.testerS.Pencil (one k) g.t.s)
    {u} {z : t.P.right.Sibling t.c u}
    (w : t.P.right.Monitor s x.focus.gauge.ink π z) :
    g.price.Display (Probe.price _ x.focus.price (pt g.z)) (D.a.φ.hom ≫ w.flame p).h := by
  have m := x.focus.ready.tails.metal
  have : Finite t.L.ι := inferInstanceAs (Finite t.F)
  have v : t.L.venue.Passport t.N.venue (.id _) 1 D.a.φ.hom :=
    .of_shows a.bench b.bench (Lab.Route.enters_id _) (fun _ h => D.a.shows h)
  have h : Light.Softly t.N.venue (w.flame p) g.t.s 1 :=
    w.softly p m b.fuel b.bench
  have h' : Light.Softly t.L.venue (D.a.φ.hom ≫ w.flame p) g.t.s 1 := by
    rw [← one_mul (1:ℝ)]
    exact h.comp v.safe (fun _ => rfl) (fun _ => v.quotes)
  exact h'.display a.bench r.redeem (fun _ => high) r.closed m

end Paydesk

open FolioSleeve

theorem braid
    [Forge.DialLaw]
    {U : UFrame I} {p : Shears U} {f : Starlight} {m n w F r vol c}
    (h : p.Weal (f.years I) m n w F r vol)
    (D : Paydesk (booklet f p m n w F c) p.dims (policy p)) :
    D.Braid := by
  have := ZenithLaw.proved
  have := haveCanvasLaw
  have := haveCastLaw
  have := FullTest.paintLaw
  let P := (booklet f p m n w F c).P.right
  have a := h.new.age
  have sel := Coax.selvedge P a
  exact {
    fuel := (Bonus.Port.unity_fuel (FullTest.PaintLaw.armed P a D.policy.armed)).2
    bench := (ZenithLaw.polished a).toProduction.valid.bench c
    white := fun w => sleevePencil P a sel p.tempo ⟨_,p.edge,p.lit_sibling⟩ D.policy.armed w
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
