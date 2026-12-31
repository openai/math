module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MovePath
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Travel

/-!
# Enhanced through crossings

Pans over an actual passage (`knob`). Mirrors `Illum.Screen`, `IllumSwim`
and `Illum.Travel`, replacing the comparisons there with enhanced comparisons
via `Gear.lampSquare`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Gear.Gels]
section
variable {I : Type} [Serre.Available.{0}]
namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw]
variable [Lab.BookLaw] [CanvasLaw] [Test.RFLaw] [Db.Law] [CastLaw]
open Probe

@[implicit_reducible]
def knob [ClearFilmLaw] : r.Handle where
  atRoot := r.matinee.atSeat
  sounds := r.passage.sounds

section
variable [ClearFilmLaw] (a : r.A) (b : r.B)
variable {σ : Type} [Fintype σ] {deg : σ → ℕ}
  {v : Lab.Stencil σ r.left.ι} {t : Lab.Stencil σ r.right.ι}

variable (tr : r.left.fol.studio.test.Pencil deg v) (tr2 : r.right.fol.studio.test.Pencil deg t)

variable (cover : v.Covers r.left.L) (high : (r.left.fol.studio.film tr).High)
  (route : ∀ z, t.route z = r.F.route r.G (v.route z))
  (e : ((r.right.fol.studio.film tr2).pre r.seeds).Match (r.left.fol.studio.film tr))
include cover high route

omit [ClearFilmLaw] in
lemma peek (x : r.left.Seed) (l : Line ℚ deg) (u : (r.left.fol.studio.film tr).live x l) :
    Gear.Peek r.through (Graph.Rep.isoAt r.door x)
      (a.focus.gaze (tr.f.obj l)) (b.focus.gaze (tr2.f.obj l))
      (a.ready.step x _ u)
      (b.ready.step _ _ (e.live u))
      ((a.focus.gauge.ink.up.mapIso (e.iso x l u)).symm) := by
  let α := a.focus.gauge.ink
  let β := b.focus.gauge.ink
  have A : α.Good 1 := a.ready.tails.toGood
  have B : β.Good 1 := b.ready.tails.toGood
  let X := r.left.fol.studio
  let Y := r.right.fol.studio
  let f₁ : X.Sightline _ r.c α := a.ready.chart
  let f₂ : Y.Sightline _ r.c β := b.ready.chart
  have v := r.old.prod.valid
  have w := r.new.prod.valid
  obtain ⟨p,_,gel⟩ := Gear.lampSquare r.admission.source.ready
    A.metal r.door (high.positive α) (f₁.frame tr)
    (((f₂.frame tr2).fpre r.seeds).usingMatch (e.post α.up))
    cover (v.shines _ A tr)
    (((w.softly _ B tr2).shines_new r.admission.target.staffed.bench r.admits route).comp
      (fun _ => r.admission.points.shows_new
        r.admission.source.staffed.bench r.admission.target.staffed.bench r.admits))
  refine Gear.Peek.change (Gear.Gels.lampTrace _ _ α tr l)
    (Gear.Gels.lampTrace _ _ β tr2 l) ?_
  have h := Gear.Peek.lamp (e.post α.up) p x l u (gel l)
  erw [Light.Frame.fpre_iso,Studio.Sightline.frame_iso,Studio.Sightline.frame_iso] at h
  exact h

lemma pin (l : Line ℚ deg) (u : (r.left.fol.studio.film tr).live r.left.root l) :
    Gear.Draw (a.focus.gaze (tr.f.obj l)) (r.through.seq (b.focus.gaze (tr2.f.obj l))) (f.money U).H0
      (a.ready.snap r.left.root (tr.f.obj l) u)
      (((b.focus.Γ (tr2.f.obj l)).iso r.knob.atRoot).trans
        (b.ready.snap (r.seeds.obj r.left.root) (tr2.f.obj l) (e.live u)))
      (rawIso (e.iso r.left.root l u)).symm := by
  have h := r.peek a b tr tr2 cover high route e _ l u
  have d := h.draw a.focus.gauge.Y.H0
  exact d.resize_three (a.ready.tails.settle.app _) (a.ready.tails.settle.app _) (a.ready.tails.settle.natural _)

end

variable [ClearFilmLaw] [Forge.DialLaw] [Bare.Hand]

lemma specks {k : r.Kite} (o : r.Opens k) {w : Qty} (h : r.F.White w) (a : r.A) (b : r.B) :
    r.knob.Specks a b (r.srcEye h) (r.tgtEye h) (r.glide o h) :=
  r.pin a b r.tr r.tr' r.F.window_covers r.high (r.F.window_face r.G)
    (r.align o) (r.line w) (r.srcEye h).live

variable [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]

lemma pans
    (left : Pool False f U r.F r.m r.c)
    (right : Pool False f U r.G r.n r.c)
    (mid : r.Dip False) :
    r.knob.Pans := by
  obtain ⟨k,o,t⟩ := mid
  intro a b s u i j w wi wj
  have h : r.F.White w := wi ▸ i.ok.live
  let i' := Objective.Scope.widen s.top i
  let j' := Objective.Scope.widen u.top j
  change ∃ δ, r.Traverse False w a b i' j' δ ∧ r.knob.Wires a b i' j' δ
  obtain ⟨α,l⟩ := a.swings r.old (i := i') wi (r.srcW h)
  obtain ⟨β,n⟩ := b.swings r.new (r.tgtW h) (j := j') wj
  have d := (t w h).post (right n)
  refine ⟨a.bundleWire b i' j' (α.trans ((r.glide o h).trans β)),
    ⟨_,r.srcW h,_,_,a.skates (left l),a.up b d,a.bun_seq b i' _ j' ..⟩,?_⟩
  exact r.knob.caught l (r.specks o h a b) n

end Crossing
end

variable [DayLaw] [Forge.DialLaw] [Bare.Hand]
variable [Lab.BookLaw] [CanvasLaw] [Test.RFLaw] [CastLaw] [ClearFilmLaw]
variable [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]

theorem panLaw (w : ∃ k : Kite.Mill, k.Wide) : PanLaw where
  spray g _ _ _ _ h := g.spray h
  entry := by
    intro I _ _ f U r
    obtain ⟨_,w⟩ := w
    have u := w r.new.aboard
    have e := r.placed.scaled
    have e' := r.tgt.scaled
    have o : r.Opens _ :=
      ⟨u.support e e' r.new.exterior,u.firm e e' r.new.exterior⟩
    exact ⟨_, r.pans (easyPool r.old) (easyPool r.new) (r.dip o (fun _ => r.shallow o))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
