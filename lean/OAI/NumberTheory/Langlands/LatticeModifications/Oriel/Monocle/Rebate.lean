module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Lathe
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-! # Rebate at a fixed wire output -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

namespace Monocle

variable (v : Monocle t U F a m)

lemma range {p : Sheet (x.machine m).N ℚ} (h : Val U F a m p)
    {y : ℚ} (i : p.tag.yaw = y)
    {r : Receipts (x.machine m) p.box} (b : r.Valid U) :
    (v.ι h).range = cut t U F a m y (v.ok h) r := by
  subst y
  exact v.claim h r b

lemma rebate {p : Sheet (x.machine m).N ℚ} {u : Entry I ℚ} (h : Val U F a m p)
    (k : Val U F a m ⟨p.box,u⟩) (zero : u.yaw = 0) :
    v.see.map ((t.bill U F a m).reader.map p ⟨p.box,u⟩ (.id _ _)) ≫ₐ v.ι k =
      v.ι h := by
  erw [v.toMonoView.natural_full h k _ (v.whole k zero)]
  have eq : v.fire h k (.id _ _) = aid _ := by
    change (step x U).map (v.glow h) (v.glow h) ((x.viewer m).map (.id _ p.box)) = _
    rw [show (x.viewer m).map (.id _ p.box) = _ from funext ((x.viewer m).map_id p.box)]
    exact (step x U).map_aid _
  rw [eq,Mor.seq_aid]

lemma rebate_stamp (d : Batch (x.machine m).N) (b : Grain (x.machine m).N) (c : Batch (x.machine m).N)
    {s u : Entry I ℚ} (h : Val U F a m ⟨(d.mul b.box).mul c,s⟩)
    (k : Val U F a m ⟨(d.mul b.box).mul c,u⟩) (zero : u.yaw = 0) :
    v.see.map ((t.bill U F a m).reader.map ⟨(d.mul b.box).mul c,s⟩ ⟨(d.mul b.box).mul c,u⟩
      (((Shoot.id _ b).mx.wl d).wr c)) ≫ₐ v.ι k = v.ι h := by
  rw [Shoot.mx_id,MX.wl_id,MX.wr_id]
  exact v.rebate h k zero

end Monocle
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
