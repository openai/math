module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
public import OAI.NumberTheory.Langlands.LatticeModifications.HemKnot.Tow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Seam.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Overcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-!
# Comparison at an aged knot
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Dust Supply Emission PIT
open scoped Ac

namespace HemKnot

open ArithmeticShtukas
open _root_.CategoryTheory Probe

section
variable {I : Type} {M : Machine I} {r : M.Gearing}
  {T : Type} [SmallCategory T]

private abbrev strokes (A : Abacus M Idle T) (r : M.Gearing) :=
  ∀ {x y}, (x ⟶ y) → MX (M.regear r) (A.ruler.reel.packet x) (A.ruler.reel.packet y)

private abbrev second (A : Abacus M Idle T) (p : strokes A r) :
    Abacus (M.regear r) Idle T :=
  ⟨⟨A.stamp.mark,A.stamp.aux⟩,
    ⟨⟨A.ruler.reel.packet,p⟩,A.ruler.tag⟩⟩

private def Mirrors (f : M.Seam r) (U : UFrame I) (A : Abacus M Idle T)
    (B : Abacus (M.regear r) Idle T) : Prop :=
  ∃ p, B = second A p ∧
    ∀ {x y} (e : x ⟶ y), f.Sews U (A.ruler.reel.map e) (p e)

variable {σ : Type} [Finite σ] {z : σ → Forge M}

private lemma mirrors_dye [TintLaw] (f : M.Seam r) (U : UFrame I) (s : Stamp M)
    (x : Forge.Wheel z) (q : Forge.Revisions z r) (θ : σ → ℚ →+ Entry I Idle)
    (h : ∀ᶠ i in U.f, (f i).Law) :
    Mirrors f U ⟨s, x.ruler θ⟩
      ⟨⟨s.mark, s.aux⟩,(x.dye (fun i => (f i).app) q).ruler θ⟩ :=
  ⟨(x.dye (fun i => (f i).app) q).reel.map, rfl, fun e => x.reel_sews f q h e⟩
end

private lemma fare {G : DG.Graph} {T : Type} [SmallCategory T]
    {H : Heart} (x y : Roll G T H.C)
    (live : ∀ i t, x.live i t → y.live i t)
    (c : ∀ i t, Mor (x.obj i t) (y.obj i t))
    (iso : ∀ i t, x.live i t → (c i t).IsIso)
    (test : ∀ i {t u} (p : t ⟶ u), x.live i t → x.live i u →
      x.map i p ≫ₐ c i u = c i t ≫ₐ y.map i p)
    (edge : ∀ {i j} (e : G.edge i j) t, x.live i t → x.live j t →
      x.stroke e t ≫ₐ c j t = c i t ≫ₐ y.stroke e t) :
    Roll.Faired H H x y 1 1 1 := by
  let d i t l : x.obj i t ≅ y.obj i t :=
    ⟨_,_, (iso i t l).iso.hom_inv, (iso i t l).iso.inv_hom⟩
  suffices y.Match x from by simpa using (Roll.Faired.identical (x := 1) (y := 1) this)
  refine ⟨live _ _, fun i t l => (d i t l).symm, ?_, ?_⟩
  · intro i t u p l m
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (test i p l m).symm
  · intro i j e t l m
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (edge e t l m).symm


-- Roll comparison, phrased with raw years data to reduce unfolding cost.
section
variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {r : M.Gearing}
  {T : Type} [SmallCategory T]

private abbrev bill (W : Wharf M) (v : Viewer M) (H : Hedge M) (t : Stamp M) :
    Playbill M Idle W.st.F where
  edict := bare W v
  reader := v.reader W.st.U
  grove := H.grove
  stamp := t

private abbrev bill₂ (W : Wharf M) (v : Viewer M) (H : Hedge M) (t : Stamp (M.regear r)) :
    Playbill (M.regear r) Idle W.st.F :=
  bill (M := M.regear r) ⟨W.st,W.roles,W.region,.any _⟩ (Machine.Seam.red v r) (H.regear r) t

private lemma rollMatch (f : M.Seam r) (W : Wharf M) (v : Viewer M)
    (H : Hedge M) (t : Stamp M) (t' : Stamp (M.regear r))
    (A : Abacus M Idle T) (B : Abacus (M.regear r) Idle T)
    (w : f.Plays W.st v)
    (mir : Mirrors f W.st.U A B) (l : A.Loaded (bill W v H t) (.id _)) :
    Roll.Faired (bill W v H t).reader.heart (bill₂ W v H t').reader.heart
      (A.roll (bill W v H t)) ((B.roll (bill₂ W v H t')).pre (f.seeds H (bareHead W.st.F).eff))
        1 1 1 := by
  obtain ⟨p,rfl,hp⟩ := mir
  refine fare _ _ (fun _ _ => id)
    (fun i a => f.glowMap W.st.U _ (A.plate (bill W v H t) i a)) ?_ ?_ ?_
  · exact fun i a x => w.iso (l.lit x)
  · intro i a b e hi hj
    exact w.square (l.lit hi) (l.lit hj)
      (w.works.wl (hp e) (A.start (bill W v H t) i).box)
  · intro i j e a hi hj
    exact w.square (l.lit hi) (l.lit hj)
      (w.works.wr (w.works.wl (w.works.seeds_mx H _ e) A.stamp.batch)
        ((A.ruler.sheet a).box))

end

variable {I : Type} {K : Ac.{0}} [Tensor K] {E : Costumer K} {S T : Theme I}
  (k : HemKnot E S T) (s : ℕ → ℕ) (F : Face)

abbrev original := k.old.wheel k.oldPolicy s k.m F F

private abbrev tint :
    Forge.Revisions (k.old.spokes k.oldPolicy k.m (F.daylot s)) k.gears :=
  fun a => (k.fresh.spokes k.freshPolicy k.n (F.daylot s) a).allow

private abbrev dyes (k : HemKnot E S T) := fun i => (k.seam i).app

private abbrev twin : k.fresh.Daywheel k.freshPolicy s k.n F :=
  (k.original s F).dye k.dyes (k.tint s F)

private abbrev A := k.old.anchor k.oldPolicy s F k.m

private abbrev B : Abacus (k.fresh.machine k.n) Idle (Line ℚ (F.degrees s)) :=
  ⟨k.fresh.scenery.stamp k.n F, (k.twin s F).ruler⟩

variable {k s F} {U : UFrame I} {d : Deck U}

variable [ChartKit]
  (h : k.Fitting U)
  (a : k.old.Age U k.oldPolicy s d F k.m)
  (b : k.fresh.Age U k.freshPolicy s d F k.n)

include h a b

private lemma plays : k.seam.Plays (k.m.station U F) (k.old.viewer k.m) :=
  ⟨h.hem.works a.sound F, a.bright, b.bright, fun i => (a.lamp i).scale⟩

private lemma ready : (k.twin s F).Ready U F := by
  have r := a.ready (A := F) fun _ => id
  have p (i : F) :
      (k.old.spokes k.oldPolicy k.m (F.daylot s) i).Paints (k.old.wharf k.m U F)
        (k.fresh.wharf k.n U F) k.dyes (k.tint s F i) := by
    refine ⟨rfl, .of_forall fun _ => le_rfl, fun _ => id, fun _ => rfl,
      .of_forall fun _ _ => id, ?_⟩
    filter_upwards [h.hem.posts a.sound] with i hi _ _ A chip v hv
    exact ⟨hv.1,trivial,hi A chip.legal v hv.2.2⟩
  refine Years.Floatwheel.Ready.of_ready b (Face.daylot_ok fun _ => id) ?_ r.disj
  exact fun i => (p i).ready (r.deploy i).toReady

variable [Serre.Available.{0}] [Forge.DialLaw]

private abbrev amber (k : HemKnot E S T) (U : UFrame I) (F : Face) :=
  (k.old.stage U).bill F k.m

private abbrev white (k : HemKnot E S T) (U : UFrame I) (F : Face) :=
  (k.fresh.stage U).bill F k.n

private lemma valid :
    (k.B s F).Valid (k.white U F) (F.window F) 1 (k.seeds U F) := by
  have v := (ready h a b).valid b b.atMark
  exact ⟨v.toPlaced.pre (k.seeds U F), v.calibrated⟩

variable [TintLaw]

omit [Serre.Available] [Forge.DialLaw] in
private lemma mirrors :
    Mirrors k.seam U (k.A s F) (k.B s F) :=
  mirrors_dye k.seam U _ (k.original s F) (k.tint s F)
    (fun i => ((F.daylot s).ray i).path) ((plays h a b).works.mono fun _ e => e.1)

variable [DayLaw]

private lemma link :
    Nonempty (TillLink (k.amber U F) (k.white U F) (k.seeds U F) F.cone (.id _) 1) := by
  have va : (k.A s F).Valid (k.amber U F) (F.window F) 1 (.id _) := a.anchor
  have p := a.polished
  have m := rollMatch k.seam (k.old.wharf k.m U F) (k.old.viewer k.m)
    (k.L₁ U F).hedge (k.amber U F).stamp (k.white U F).stamp
    _ _ (plays h a b) (mirrors h a b) (va.loaded p.toSetup)
  rw [← F.route_self]
  exact ⟨TillLink.pane va (valid h a b) p.toStocked rfl m⟩

lemma Fitting.hooked [CanvasLaw] [CastLaw] [Test.RFLaw] (σ : Seal.Mode) :
    (k.helix U).Hooked σ F := by
  have z := (link h a b).some.points a.polished b.polished σ σ
    (Lab.Chart.admits _ (Lab.Route.enters_id _)) le_rfl
  exact Ketch.Helix.GoodHook.hooked ⟨h.pulls z.gen.some,z.toPassport⟩

end HemKnot
end OAI.NumberTheory.Langlands.LatticeModifications
