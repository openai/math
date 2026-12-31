module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Ignition
import OAI.NumberTheory.Langlands.UFrame.Diagonal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Passing gate scores to a nearby size limit

We require achieving scores at arbitrarily good approximations to
the desired size (here measured by the inverse parameter), even with
possibly larger kernels there. Then we achieve it exactly.
Diagonalize gates and representatives, controlling also the inclusion
of the desired kernel by testing yearly gaps. So after diagonalizing,
we still meet that inclusion, and we clip the representative to
hit the desired kernel exactly; clipping can only help the gate.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open PIT Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {U : UFrame I}
  {p : Lamps M} [Serre.Available.{0}]
  {X Y Z : Batch M.N}
  {q : Pattern M X Y Z} {K : Sb (meal U p Z)} {s δ : ℝ}

lemma Ignites.velour [U.CI]
    (bright : ∀ᶠ i in U.f, (p i).Bright)
    (fit : (plank U p).ok (glow p Z))
    (near : ∀ ε : ℝ, 0 < ε → ∃ t L,
      |s⁻¹ - t⁻¹| ≤ ε ∧ K ≤ L ∧ Ignites q L t δ) :
    Ignites q K s δ := by
  obtain ⟨k, rfl⟩ := (plank U p).totalSub_surjective _ K
  obtain ⟨b,-,bp,bz⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  choose t L close larger win using fun n => near _ (bp n).1
  choose l hits gate using win
  choose D E η hd he hp using gate

  let P (ε : ℝ) (n : ℕ) (i : I) :=
    gap (k i) (l n i) < ε ∧
    dist ((M.bench i).rank (D n i)) 1 < ε ∧
    dist ((M.bench i).rank (E n i)) s⁻¹ < ε ∧
    (1-δ) * len _ (meal U p X) - ε ≤ gatePrice q (l n) (η n) i
  have good (m) : ∀ᶠ n in atTop, ∀ᶠ i in U.f, P (b m) n i := by
    filter_upwards [bz.eventually (gt_mem_nhds (bp m).1)] with n bn
    have ct : dist (t n)⁻¹ s⁻¹ < b m := by
      rw [dist_comm,Real.dist_eq]
      exact (close n).trans_lt bn
    have gl := arm_gap U k (l n) fit
    rw [hits n] at gl
    filter_upwards [
        gl.eventually (gt_mem_nhds ((gap_nonpos.mpr (larger n)).trans_lt (bp m).1)),
        Metric.tendsto_nhds.mp (hd n) _ (bp m).1,
        (he n).eventually (Metric.isOpen_ball.mem_nhds ct),hp n _ (bp m).1]
      with i g d e p
    exact ⟨g,d,e,p⟩
  obtain ⟨j,diag⟩ := U.diagonal_countable atTop _ good
  have best (ε : ℝ) (pos : 0 < ε) : ∀ᶠ i in U.f, P ε (j i) i := by
    obtain ⟨m,small⟩ := (bz.eventually (gt_mem_nhds pos)).exists
    filter_upwards [diag m] with i u
    exact ⟨u.1.trans small, u.2.1.trans small, u.2.2.1.trans small,
      (sub_le_sub_left small.le _).trans u.2.2.2⟩

  let r : Arm p Z := fun i => l (j i) i
  have pass : (plank U p).totalSub _ k ≤ (plank U p).totalSub _ r := by
    apply gap_nonpos.mp
    refine le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_
    exact le_of_tendsto (arm_gap U k r fit) ((best _ pos).mono fun _ u => u.1.le)
  refine ⟨fun i => k i ⊓ r i, ?_, fun i => D (j i) i, fun i => E (j i) i,
    fun i => η (j i) i, ?_, ?_, ?_⟩
  · rw [ULPlan.totalSub_inf,inf_of_le_left pass]
  · exact Metric.tendsto_nhds.mpr fun _ pos => (best _ pos).mono fun _ u => u.2.1
  · exact Metric.tendsto_nhds.mpr fun _ pos => (best _ pos).mono fun _ u => u.2.2.1
  · intro ε pos
    filter_upwards [best ε pos, bright] with i u bi
    exact u.2.2.2.trans (gap_anti_right (bi.wr_mono inf_le_right _) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
