module

public import OAI.NumberTheory.ShaAV.SF.Activation.Offset
public import OAI.NumberTheory.ShaFiniteness.Activation.Rental

/- Modified from ShaFiniteness.Activation.Operator; see also credits in ShaFiniteness. -/

/-!
# Switch operator properties

An operator acts off the probe, so commutes with any pure probe
operator, preserves probe freshness and fixes the offset scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

/-- Core properties also shared by torsion endpoints. -/
structure Operator (T : d.script.Bop) : Prop where
  eligible (σ) : Eligible d.n c.l.safe (T σ)
  onPool : T.On w.pool

namespace Operator

variable {c w} {T : d.script.Bop} (h : c.Operator w T)
include h

lemma rat : T.Rat := fun σ => (h.eligible σ).rat

lemma bijective : Function.Bijective (c.P.act T) :=
  c.full.eligible_bijective h.eligible

lemma commute {R : d.script.Bop} (p : R.Pure) (q : R.On w.probe) : Commute T R :=
  (q.commute h.onPool p w.orth.symm).symm

lemma stable_offset (t) : (c.P.act T).Stable (cut (c.offset w N) t) := by
  rw [cut_offset, ← Obj.Hom.map_top]
  exact Obj.Hom.Stable.top.map (c.P.act_commute h.rat (d.script.rat_lift (Op.rat_blocks ..))
    (h.commute (fun _ => Op.pure_blocks ..) (fun _ => OnPort.blocks ..))).eq

lemma unwarp_offset : unwarp (c.P.act T) (c.offset w N) = c.offset w N :=
  unwarp_eq (h.stable_offset N)

lemma fresh {x : c.Flag} (k : ∀ t, c.P.Fresh w.probe (cut x t)) (t) :
    c.P.Fresh w.probe (cut (unwarp (c.P.act T) x) t) := by
  rw [cut_unwarp h.bijective]
  exact (k t).comap h.rat h.onPool w.orth.symm

end Operator

lemma operator {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : SpecsV w J c.l s T) : c.Operator w T :=
  ⟨h.eligible,h.onPool⟩

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
