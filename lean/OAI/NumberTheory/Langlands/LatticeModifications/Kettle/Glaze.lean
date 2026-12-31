module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal.Savor
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Frosting
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plate

/-!
Slate matches a printed fee at residual strings.
Thus get the Flavor property using:
* watcher back strings representative (in the limit-tagged scene),
* change to residual with same pilot, by tag nearness,
* read change both calibrated scenes is same via pilot.

No need approximations on fee at this conversion, or
calibration prelimit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Filter Link Campaign Tags.String
variable {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {r : Station I l y} {a : Badges}

private lemma back_cast {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B} {Z}
    (G : g.Guard y Z) {v : I → Venue l y} {i} (x : (v i).Pose Z)
    {day : (Scene.residual (g.shape g.base) l.field).Strings} {d}
    (near : Scene.CrossNear (.const d) day
      ((G.watcher v).strings (G.watcher_views v) i x))
    (j) :
    Synch d (cast (congrArg l.RootDay (G.eq j)) (day j)) ((x.pair (G.index j)).string false) := by
  rw [G.watcher_strings] at near
  induction G using Rise.Guard.casesRefl
  exact ⟨near.lat j, near.aux j⟩


attribute [local instance_reducible] Roster.duo Spark.diadem

variable {L : Patch l} {h : L.Fit} {d δ : ℝ} {s : Spark l} {m : ℕ}

private lemma relay (k : Crown (s.diadem h m)) (X : (s.diadem h m).Rig)
    (g : L.Around d δ r a) (hv : s.v ≤ d) (hr : r.Valid U a) :
    let G := g.guard h
    ∀ᶠ i in U.f, ∀ x : r.poses a i,
      ∃ day : (Scene.residual h.shape.duo l.field).Strings,
        (∀ j, Synch (s.v/4) (g.bayCast j (day (j,())))
          ((x.pair (g.bay j)).string false)) ∧
        ∀ u, (k.lamp X (G.tags r.v0)).raw (G.watcher r.v) (G.watcher_views _) u i x =
          X.M.read X.r s.t day (l.ballot (Bool × Unit) (fun j => x.label (g.bay j.1))) u := by
  intro G
  let C := h.rise.twin.scene h.rise.twin.base (G.tags r.v0)
  let C' := Scene.residual (h.rise.twin.shape h.rise.twin.base) l.field
  have near : Scene.TagsNear C C' (s.v/4) := by
    apply Scene.TagsNear.mono (t := d) _ (by linarith [s.pos])
    intro i
    let w := h.rise.twin.panel h.rise.twin.base i
    change (r.v0.tag (L.slot w.1.1) w.2).α - p.val ∈ _
    cases w.1.1
    · exact g.shallow _
    · simpa only [Patch.slot, ← g.pair0] using g.shallow w.2

  have cal : X.M.Calibrated X.r s.t C :=
    k.epoch.cal (s.stamp.active _ _ m _ (s.fits h hr g hv)) X
  have cal' : X.M.Calibrated X.r s.t C' :=
    k.epoch.cal (s.active h m) X
  let w := G.watcher r.v
  filter_upwards [w.close (G.watcher_views _) hr.v (G.sees r.v0) (s.v/4)] with i hi x
  let yr := w.back (G.watcher_views _) C i x
  obtain ⟨fr,hfr⟩ := Scene.strings_surjective yr
  obtain ⟨fr',pi,cross⟩ := fr.exists_rep_pilot C'
  refine ⟨fr'.strings, fun j => ?_, fun u => ?_⟩
  · apply back_cast G x (v := r.v) _ (j,())
    refine (cross _ near).symm.trans ?_
    rw [hfr]
    exact (hi.rep_cross _).symm
  · let z := l.ballot (Bool × Unit) (fun j => x.label (g.bay j.1))
    have eq : X.M.read X.r s.t yr z = X.M.read X.r s.t fr'.strings z := by
      rw [← cal.reads _ _ fr hfr, pi]
      exact cal'.reads _ _ _ rfl
    exact DFunLike.congr_fun eq u

variable {A B : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    [Lattice B] [Ranked B] [Lowers B] [OrderBot B]
    {P : Surface (U.Sky (r.poses a)) A} {V : Surface (U.Sky (r.poses a)) B}
variable {fan : Fan h.shape} {w : fan.Wrap} {O : Layer h.shape}
    {hh : (1 : ℕ∞) ≤ O.level} {J : Type} {b : J → Wall.Badge h.shape (l.roster Unit).home}
    {K : Type} [Fintype K] [Fintype J]

theorem glaze {k : Crown (s.diadem h m)} {X : (s.diadem h m).Rig}
    (g : L.Around d δ r a) (hv : s.v ≤ d) (hr : r.Valid U a)
    {D : ℝ} {u} (hu : h.shape.duo.ValidWidth (u - D • h.shape.duo.principal))
    (law : let G := g.guard h
        let n := k.lamp X (G.tags r.v0)
        n.Proper ∧ (n.ward r U a (G.watcher r.v) (G.watcher_views _)
          (X.farm.hrz u)).Full V (r.Home U a))
    {M : Meal w hh b K} {dial : fan.Dial} (hs : M.Savor dial D X (k.crop X))
    (z : ℝ) {e : ℝ} (nn : 0 ≤ e) (nn' : 0 ≤ 1-e-e^2) :
    Catkin.Artifact g P V (slate h M.g) (s.v/4) z e (M.margin s) M.H
      (r.s0.sigma a * M.charge s dial e) := by
  obtain ⟨p,hp,hq⟩ := hs
  unfold Meal.charge Meal.margin
  rw [← dim_duo]
  refine flavor_artifact law.1 law.2 ?_ (hq u hu).1 (hq u hu).2 nn nn' z
  filter_upwards [relay k X g hv hr] with i hi x
  obtain ⟨day,synch,raw⟩ := hi x
  refine ⟨fun j => day (j,()),synch,?_⟩
  have eq := congrArg bank <| funext fun t : Snack K => ((raw (p t)).trans (hp ..))
  exact eq.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
