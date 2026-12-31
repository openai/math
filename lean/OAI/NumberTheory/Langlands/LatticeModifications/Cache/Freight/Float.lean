module

public import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Gusting
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Scrip
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-! Stack as eligible Swell. Apply a stamp-change scrip. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Tube Cuisine Tide

variable {s : PIT.Station I} {L : Lamps M}
variable {D : Type} [AddCommGroup D] {p q : Sheet M.N D} {a b : Stamp M}

structure Flight (s : PIT.Station I) (a : Stamp M) (p q : Sheet M.N D) : Prop where
  scale : a.Scaled s 1
  load : LoadPair M s p q
  left : a.Fits s p.box
  right : a.Fits s q.box
  white : s.F.White (p.tag.width + q.tag.width)

theorem Flight.swell (w : Flight s a p q) :
    Swell M s (p.tag.width + q.tag.width) (stack a.batch p.box q.box)
      (p.tag.year + q.tag.year) a.mark (rank M s.U p.box * rank M s.U q.box) := by
  have m := (w.load.marked w.scale w.left w.right).resetYaw ()
  rw [tagLoad] at m
  have c := (w.scale.hasMass.mul w.load.left).mul w.load.right
  rw [one_mul] at c
  exact ⟨m,w.white,c⟩

theorem neutral_id (s : PIT.Station I) (g : ∀ i, (L i).Good) (u) :
    (Tape.id M u).Neutral s L := by
  rw [Tape.neutral_damage]
  change Tendsto (fun i => (L i).damage ((Tape.id M u).fire i)) _ _
  refine tendsto_const_nhds.congr fun i => Eq.symm ?_
  rw [Tape.fire_id]
  exact (g i).damage_iso (IsoA.refl _).hom_isIso

theorem buoyant_id {x : Qty} {u}
    (g : ∀ i, (L i).Good) (h : Swarm (M := M) s x u) :
    Buoyant s L x (Tape.id M u) :=
  ⟨h,h, neutral_id s g _, u.use, h.spare,
    fun _ _ _ _ => by rw [Tape.wr_id]; exact neutral_id s g _⟩

variable {R : Region M} {k : Road a.batch b.batch}

theorem Scrip.uses (h : Scrip s L R a b k) : k.All (fun f => f.Uses s.U R) := by
  cases h with
  | rest => exact Tape.uses_id
  | kite z g => exact (all_kiteRoad ..).mpr g.support

theorem Scrip.flight (h : Scrip s L R a b k)
    (pad : 0 ≤ s.pad) (ne : s.F.Nonempty) (g : ∀ i, (L i).Good)
    (u : Flight s a p q) (v : Flight s b p q) :
    k.All fun f => Buoyant s L (p.tag.width + q.tag.width) ((f.wr p.box).wr q.box) := by
  cases h with
  | rest =>
    change Buoyant s L _ (((Tape.id M _).wr p.box).wr q.box)
    rw [Tape.wr_id,Tape.wr_id]
    exact buoyant_id g (u.swell.swarm pad)
  | kite z w =>
    rw [all_kiteRoad]
    exact gusting pad ne g u.scale.toLies v.scale.toLies w.blows u.load u.white
      (u.load.fits u.left u.right) (v.load.fits v.left v.right)

