module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sees
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Sliding through screens -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Probe

def rawIso {C : Ac} {x y : C} (i : x ≅ y) : IsoA x y :=
  ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

section
variable {ι σ : Type} {d : σ → ℕ} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {D : DGCat.{0}} {F : (A.sec m).C ⟶ D} {M : Metal}
  {J : Light (A.sec m).C M d} {K : Light D M d}
  {G : Graph} {R S : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}
  {z : G.Rep (A.sec m).C.Obj}
  {w : z.post F.h ≅ g} {x : Light.Frame J R z} {y : Light.Frame K S g}
lemma Sees.lamp (e : S.Match R) (p : LampSquare w x (y.usingMatch e))
    (i t) (u : R.live i t) :
    Sees (F := F.h) (Graph.Rep.isoAt w i) (Light.trace J t) (Light.trace K t)
      (x.iso i t u) (y.iso i t (e.live u)) (e.iso i t u).symm :=
  ⟨p.line t,p.line_sq i t u⟩
end

variable {I : Type} [Serre.Available.{0}]
namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw]
variable [Lab.BookLaw] [CanvasLaw] [Test.RFLaw] [Db.Law] [CastLaw]
open Probe

variable (a : r.A) (b : r.B)
variable {σ : Type} [Fintype σ] {deg : σ → ℕ}
  {v : Lab.Stencil σ r.left.ι} {t : Lab.Stencil σ r.right.ι}

variable (tr : r.left.fol.studio.test.Pencil deg v) (tr2 : r.right.fol.studio.test.Pencil deg t)

variable (cover : v.Covers r.left.L) (high : (r.left.fol.studio.film tr).High)
  (route : ∀ z, t.route z = r.F.route r.G (v.route z))
  (e : ((r.right.fol.studio.film tr2).pre r.seeds).Match (r.left.fol.studio.film tr))
include cover high route

lemma projects (x : r.left.Seed) (l : Line ℚ deg) (u : (r.left.fol.studio.film tr).live x l) :
    Sees (F := r.go.h) (Graph.Rep.isoAt r.door x)
      (a.focus.gauge.atEye (tr.f.obj l)) (b.focus.gauge.atEye (tr2.f.obj l))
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
  obtain ⟨p⟩ := r.admission.source.ready.lampSquare
    A.metal r.door (high.positive α) (f₁.frame tr)
    (((f₂.frame tr2).fpre r.seeds).usingMatch (e.post α.up))
    cover (v.shines _ A tr)
    (((w.softly _ B tr2).shines_new r.admission.target.staffed.bench r.admits route).comp
      (fun _ => r.admission.points.shows_new
        r.admission.source.staffed.bench r.admission.target.staffed.bench r.admits))
  refine Sees.of_iso (X.lampTrace _ _ α tr l) (Y.lampTrace _ _ β tr2 l)
    ?_
  have h := Sees.lamp (e.post α.up) p x l u
  erw [Light.Frame.fpre_iso,Studio.Sightline.frame_iso,Studio.Sightline.frame_iso] at h
  exact h

/-- Comparison at root from a screen match. -/
lemma spots (l : Line ℚ deg) (u : (r.left.fol.studio.film tr).live r.left.root l) :
    Spots r.matinee (a.focus.Γ (tr.f.obj l)) (b.focus.Γ (tr2.f.obj l))
      (a.ready.snap r.left.root (tr.f.obj l) u)
      (b.ready.snap (r.seeds.obj r.left.root) (tr2.f.obj l) (e.live u))
      (rawIso (e.iso r.left.root l u)).symm := by
  have h := r.projects a b tr tr2 cover high route e _ l u
  have post := h.spots.post a.focus.gauge.Y.H0
  exact post.adjust (a.ready.tails.settle.app _) (a.ready.tails.settle.app _) (a.ready.tails.settle.natural _)

end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
