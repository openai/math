module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Time
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.Price.Comparison
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trailer

/-! Reloaded acceleration -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG Recast

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}

abbrev Mount.patrons (k : Mount e g) := k.showpiece.action.left O.seed

variable {a : O.Scope}
variable (d : O.Acc) (k : Mount e g) (r : Lens g) (u : a.Open)

/-- More than `Tomorrow`: an actual projection witness, plus *natural*
speed comparison on spectators, globally at all eyes. -/
structure Reload extends Trailer d k r u where
  ready : (k.setup r u).Ready reel e.cast
  displays (z) : z ∈ O.L.tube → (k.setup r u).Displays reel (O.venue.P.price z)
  rise (v) : reel.Riser v
  natural (v w : f.A U) (h : ∀ i, Mor (v.rep i) (w.rep i)) :
    reel.acc.map ((k.setup r u).stage.w.map ((plan U f.H).map v w h)) ≫ₐ
      (rise w).hom =
      (rise v).hom ≫ₐ reel.dub.map (reel.useRow v) (reel.useRow w)
        (fun i => k.patrons.map (diagonalMap U (h i)))
  active (v w : f.A U) (h : Mouths f.W.stored f.regionSeed v w) :
    let s := e.toEcho.socket f.regionSeed
    let c := (k.setup r u).stage.cast
    reel.acc.map (c.map (s.port v w h)) ≫ₐ (rise w).hom =
      (rise v).hom ≫ₐ reel.dub.map (reel.useRow v) (reel.useRow w)
        (fun i => c.map (s.face v w h i))
  shows {a : _} (t : Pair.Flash reel e.cast a) (p : Pair.Flash.Script a) :
    t.Upright → t.Directs p →
    ∀ v, (t.scene (rise v)).hom = (e.cast.push (a.wire ⊗ₒ v)).hom ≫ₐ t.edited p v

  unital :
    reel.acc.map (k.setup r u).player.stop.inv ≫ₐ (rise (tUnit _)).hom =
      reel.anchor.hom ≫ₐ reel.dub.map reel.naked (reel.useRow (tUnit _))
        (fun _ => (k.setup r u).player.stop.inv)


class ReloadLaw : Prop where
  go {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {A : f.S.Request} {p s F G} {i : (f.S.theme I).Pad U}
    {c : Seal.Mode} :
    f.Bright →
    Loop.Ringing U f.y p s A F G →
    Loop.Fits A F G i →
    ∀ (b : StarFinder f U F i.data c) {e : Spool f U} (k : Mount e b.focus)
      (r : Lens b.focus) {a : (f.bare U F i.data c).Scope} (u : a.Open),
      Nonempty (Reload (f.accel c A F G i) k r u)

namespace Reload

open Album.SetUp
variable {d k r u}
variable {ι : Type} [Finite ι] {w : ι → ℕ} {p : Panel w}
variable {b : Budget} {band : (r.album a).Band p}

theorem box (v : Reload d k r u) :
    ∃ t : Pair.Flash v.reel e.cast ((k.setup r u).box band b), t.Upright :=
  accelerate v.ready.legal (fun _ => v.fast _)

theorem wired (v : Reload d k r u)
    {t : Pair.Flash v.reel e.cast ((k.setup r u).box band b)} (h : t.Upright)
    {z} (hz : z ∈ O.L.tube) (fit : band.Fits b (O.venue.P.price z)) :
    (fly (O.venue.P.price z) t).Wired :=
  ⟨wind_good t v.ready (v.displays z hz),
    implemented t v.ready.link v.ready.legal v.ready.tune h,
    fun _ => motor_good v.ready fit, fun _ => v.ready.current⟩


open _root_.CategoryTheory

theorem base [U.CI] [BUP.Law] (v : Reload d k r u) {z} (hz : z ∈ O.L.tube) :
    Beckons d (fun _ => (O.venue.P.price z).Z) (O.venue.P.price z).Z := by
  let Q := O.future.nowPrice (fun _ => O.venue.P.price z)
  intro Y X h
  erw [← (v.displays z hz).acc.charge Y, Q.Z_iso ((v.same.some.app Y).trans h.some)]
  exact (v.displays z hz).fits.tendsto_Z X


end Reload


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
