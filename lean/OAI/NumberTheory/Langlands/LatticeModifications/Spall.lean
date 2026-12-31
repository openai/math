module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catoptric.Unseal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Radiance
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# The division trick for plates

If the parameter multiplier has a scalar-depth factor, and even the
multiplier **without** that factor has a lease, obtain passage at zero pay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catoptric

open PIT Filter
open scoped Ac

variable {I D : Type} {M : Machine I} (o : Office M D) (s : Station I)

variable [Serre.Available.{0}]

lemma kill {p q : Sheet M.N D} {f g : MX M p.box q.box}
    (frac : Fracture s.U o.toViewer f g)
    (good : ∀ i, (o.lamp i).Good)
    (hp : o.Rules s p)
    (hq : o.Rules s q)
    (v : (o.lease s).pass false p q g) :
    (o.lease s).pass true p q f := by
  -- In air our map factors through this lease followed by depth.
  have e : o.airMap s g ≫ₐ (air s o.lamp).depth _ = o.airMap s f := by
    erw [Fog.depth_obj]
    unfold Viewer.airMap
    rw [← Fuse.map_seq]
    exact (air s o.lamp).map_congr (frac.eval good)
  rw [hp.pass_true_iff hq, ← e, Mor.seq_push]
  rw [hp.pass_false_iff hq] at v
  -- Depth pushes down the strike.
  exact (((air s o.lamp).depth _).push_mono (v false)).trans hq.good.deep

end OAI.NumberTheory.Langlands.LatticeModifications.Catoptric

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open Catoptric

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {B : Playbill M D ι} {o : Office M D} {b : ℕ}

theorem spall_of [Serre.Available.{0}] [CastLaw] (s : B.Stocked b) (v : B.Sent o) {k}
    (w : Ward B.edict.st o.duo B.edict.head k)
    {x y : B.seeds.Obj} (a : B.Across x y)
    (f : B.Multiplier x y) (d : Dark B.edict.st.U o.toViewer f)
    (t) (hx : B.roll.live x t) (hy : B.roll.live y t) : B.pays f t = 0 := by
  have good : ∀ i, (o.lamp i).Good := fun i => (v.laws.full i).toGood
  have read : (o.lease B.edict.st).Reads B.reader B.edict.st B.edict.head := by
    rw [v.reader]
    exact (o.monitor _ v.laws.rules).reads (fun l => l.valuable w.pad s.basic.heading)
  -- Divide before stamping.
  obtain ⟨g,dg⟩ := d.fracture good
  have e : Fracture B.edict.st.U o.toViewer (B.stampMX f t.val) (B.stampMX g t.val) :=
    (dg.wl good _).wr good _
  have r := kill o B.edict.st (p := B.plate x t.val) (q := B.plate y t.val) e good
    (v.laws.rules ((s.lit hx).valuable w.pad s.basic.heading))
    (v.laws.rules ((s.lit hy).valuable w.pad s.basic.heading))
    -- Here we use lease coverage not requiring good arrow support.
    (across_leases s w g a t hx hy)
  exact (read.kill (s.lit hx) (s.lit hy) r).2

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
