module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Tune

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {F : FieldOver R.toGround} {D : ℝ}
    {c : S.Center} {C : Scene S F} {t : Tag R.p F.K}

namespace Buoy
variable {r : F.ring} {x : C.Framed} (b : Buoy D r)

variable (ht : ∀ j, C.tag j = t)
include ht

lemma display :
    c.displayBox D x.strings = box (salt c D x) (F.surfTag t D) (c.raft D x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change Columns.span (F.beach D) (Gauge.map (F.surge D) ((x c.i).auxFrame i) ()) = _
  have e := VertexData.map_move (VertexData.map (algebraMap F.W F.Frame) (x c.i).data)
    (C.tags c.i).z (F.surge D) (.inr i)
  rw [washed ht] at e
  have comm : VertexData.map (F.surge D) (VertexData.map (algebraMap F.W F.Frame) (x c.i).data) =
      VertexData.map (algebraMap _ _) (salt c D x) := rfl
  rw [comm] at e
  have aux : Gauge.map (F.surge D) ((x c.i).auxFrame i) =
      (VertexData.map (algebraMap _ _) (salt c D x)).move (fun _ => F.surfTag t D) (.inr i) := e
  rw [aux]; rfl

variable {k : ℕ} {γ : Glow b.dock k}

lemma reflection
    (cl : Cleared c.a (F.ashore D t.α) (salt c D x))
    (white : x.pilot.badge.White)
    {w : Gauge R.n R.E (WittVector R.p R.home)}
    (home : Gauge.laurent w = x.pilot.badge.g c.i)
    (glow : Gauge.trunc k w = γ F.red b.red)
    {p : b.dock.Slip k →+* (F.pebble t D)}
    (hp : p.comp (b.dock.token k).pay = F.sieve t D)
    {s : Stave c.profile c.a (F.pebble t D)} {v}
    (hs : Spark (d := b.dock) cl γ p s)
    (hv : Decode s v) :
    c.Mirrors t D x.strings v := by
  obtain ⟨g, sub⟩ := submerge ht cl b.pos white
  let f := F.residue.toRingHom
  have wg : w = Gauge.map (b.dock.special f b.red) g :=
    Gauge.laurent_injective (home.trans (b.residue sub).symm)
  obtain ⟨g',hg',rfl⟩ := hs
  have ge : g' = Gauge.map (b.dock.token k).pay g := by
    refine b.dock.unique k R.σ f b.red b.reflects hg'.root (b.root ht cl sub k) ?_
    have e : (b.dock.exit k f b.red).comp (b.dock.token k).pay =
        JetRing.of.comp (b.dock.special f b.red) :=
      RingHom.ext (b.dock.exit_pay k f b.red)
    subst w
    exact (hg'.agrees F.red b.red).trans
      (glow.symm.trans (congrArg (fun m => Gauge.map m g) e.symm))
  subst g'
  rw [Cleared.music, ←Dock.pulse_pay, ←Gauge.map_comp_apply, hp] at hv
  rw [Center.Mirrors, display ht]
  exact cl.decode_seats (F.leg t D) (Coset.sand_inj _) (F.surf_val t D)
    (c.route t ht D x) (b.drift sub) hv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
