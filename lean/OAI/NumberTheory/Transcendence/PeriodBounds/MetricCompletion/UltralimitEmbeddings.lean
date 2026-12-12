module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.IsometricEmbeddings
public import OAI.NumberTheory.Transcendence.Schanuel.StateLimit

/-!
# A tunnel induces one between ultralimits

Similar to gates in OAI.NumberTheory.Transcendence.Schanuel.Pairing.Tangent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.WireEmbedding

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.CAT.UL Filter

variable {ι : Type} {R : Type 1} [GateSystem R]
variable {X : ι → R → Type 1} [∀ i, Wires (X i)] [∀ i A, MetricSpace (X i A)]
variable {Y : ι → R → Type 1} [∀ i, Wires (Y i)] [∀ i A, MetricSpace (Y i A)]
variable {U : Ultrafilter ι} {o : ∀ A i, X i A} (f : ∀ i, WireEmbedding (X i) (Y i))
variable {A : R}

variable (o) in
def far (A : R) (i : ι) := (f i).send (o A i)

lemma near_send {x y : ∀ i, X i A} (h : Near U x y) :
    Near U (fun i => (f i).send (x i)) (fun i => (f i).send (y i)) := by
  simpa only [Near, dist_send] using h

def dive (p : Tangent U X o A) : Tangent U Y (far o f) A :=
  (near_send f p.lim_rep.bounded).pt

lemma lim_dive {x : ∀ i, X i A} {p : Tangent U X o A} (h : Lim x p) :
    Lim (fun i => (f i).send (x i)) (dive f p) := by
  refine (near_send f p.lim_rep.bounded).lim_pt.congr_dist ?_
  simpa using p.lim_rep.dist h

variable (U o) [Pointed U X o]

instance : Pointed U Y (far o f) where
  run_near g := by
    unfold far
    simpa only [send_run] using near_send f (Pointed.run_near (U := U) (o := o) g)
  pack_near A B := by
    unfold far
    simpa only [send_pack] using near_send f (Pointed.pack_near (U := U) (o := o) A B)
  vac_near := by
    unfold far
    simpa only [send_vac] using near_send f (Pointed.vac_near (U := U) (o := o))

variable [∀ i, IsometricGates (X i)] [∀ i, IsometricGates (Y i)]

def tangent : WireEmbedding (Tangent U X o) (Tangent U Y (far o f)) where
  send := dive f
  send_vac := (lim_dive f lim_vac).unique <| by
    simpa only [send_vac] using lim_vac (U := U) (o := far o f)
  send_run g p := (lim_dive f (p.lim_rep.run g)).unique <| by
    simpa only [send_run] using (lim_dive f p.lim_rep).run g
  send_pack p q := (lim_dive f (p.lim_rep.pack q.lim_rep)).unique <| by
    simpa only [send_pack] using (lim_dive f p.lim_rep).pack (lim_dive f q.lim_rep)
  dist_send p q := tendsto_nhds_unique
    (by simpa using (lim_dive f p.lim_rep).dist (lim_dive f q.lim_rep))
    (p.lim_rep.dist q.lim_rep)

end OAI.NumberTheory.Transcendence.PeriodBounds.WireEmbedding
