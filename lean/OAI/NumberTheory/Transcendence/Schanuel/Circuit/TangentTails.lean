module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.TailLimit
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.StateLimit

/-!
# Tails in tangent wire spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Filter
open scoped Topology

section

variable {ι : Type*} (U : Ultrafilter ι) {R : Type*} [GateSystem R]
    (X : ι → R → Type*) [∀ i A, MetricSpace (X i A)] [∀ i, Wires (X i)]
    [∀ i, IsometricGates (X i)] [∀ i A, Space (X i A)] [∀ i A, Tail (X i A)]
    [∀ i, MassTail (X i)]
    (o : ∀ A i, X i A) [Pointed U X o]

instance : MassTail (Tangent U X o) where
  tailNorm_run g a b s := tendsto_nhds_unique
    ((a.lim_rep.run g).tailNorm (b.lim_rep.run g) s)
    (by simpa only [tailNorm_run] using a.lim_rep.tailNorm b.lim_rep s)
  tailNorm_pack_right a b c s := tendsto_nhds_unique
    ((a.lim_rep.pack c.lim_rep).tailNorm (b.lim_rep.pack c.lim_rep) s)
    (by simpa only [tailNorm_pack_right] using a.lim_rep.tailNorm b.lim_rep s)

end

namespace StateLimit
open Presentation
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) [E.Buffered] {A : ThermalReg w}

@[simp] lemma tailNorm_pure (x y : E A) (s : ℝ) : tailNorm (pure E x) (pure E y) s = tailNorm x y s :=
  tendsto_nhds_unique ((lim_pure E x).tailNorm (lim_pure E y) s) tendsto_const_nhds

lemma dist_run_close (d : A ⇝ A) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-3 * s / w.temp i)) (x : StateLimit E A) :
    dist (run d x) x ≤ 2 * tailNorm (cold E A) x s :=
  le_of_tendsto_of_tendsto' ((x.lim_rep.run d).dist x.lim_rep)
    (((lim_pure E (E.cold A)).tailNorm x.lim_rep s).const_mul 2)
    (fun _ => ThermalSystem.Buffered.dist_run_close d hs h _)

end StateLimit

end OAI.NumberTheory.Transcendence.Schanuel
