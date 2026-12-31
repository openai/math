module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Motor
import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Star
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.MassBasic

/-!
# The probe motor postcomposes a gate at bounded cost
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Euler

private def specCost (b : Book) (d : ℕ) (z : ℍ) : ℝ :=
  ∑ j : BoxPt (one d),
    ‖tint (one d) (here z) j‖ * b.rates.eval z |(sample j () : ℝ)|

def Book.spinLight (b : Book) (d : ℕ) (z : ℍ) : ℝ := specCost b d z

def Book.spinHeavy (b : Book) (z : ℍ) : ℝ :=
  b.rates.recover z 0 1 1 * b.rates.eval z 1

lemma Book.spinLight_nonneg (b : Book) (d : ℕ) (z : ℍ) :
    0 ≤ b.spinLight d z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (b.rates.eval_pos ..).le

lemma Book.spinHeavy_pos (b : Book) (z : ℍ) :
    0 < b.spinHeavy z :=
  mul_pos (b.rates.recover_pos ..) (b.rates.eval_pos ..)

variable [PricingAPI] {d : ℕ} {b : Book}

variable {C D : DGCat.{0}} [Stable C] [Stable D]

private lemma sample_sum (R : Drum C) (z : ℍ) (A) :
    (R.sound d z).Z A =
      ∑ j : BoxPt (one d), tint (one d) (here z) j *
        R.P.Z ((tap d C (sample j ())).obj A) := by
  refine ((Probe.model (one d) ⟨_, R.full⟩).toView.palette (here_mem z) A).trans ?_
  exact palette_sum _ _


variable {R : Drum C} {S : Drum D} {f : C ⟶ D} {k η : ℝ}

private lemma charge (s : Spin R.P S.P f.h k η)
    (book : b.Ready d) (hn : 0 ≤ η)
    (z : ℍ) (A) :
    ‖(S.sound d z).Z ((pipe d f).obj A)‖ ≤
      b.spinLight d z * η * (R.sound d z).mass A := by
  unfold Book.spinLight specCost
  rw [sample_sum, Finset.sum_mul, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro j _
  rw [norm_mul, S.P.Z_iso (objPipeTap ..)]
  have eval := (book R).budget.eval z (t := sample j ()) le_rfl A
  refine (mul_le_mul_of_nonneg_left ((s.charge _).trans
    (mul_le_mul_of_nonneg_left eval hn)) (norm_nonneg _)).trans ?_
  change ‖_‖ * (η * (_ * (R.sound d z).mass A)) ≤ _
  exact le_of_eq (by ring)

private lemma heavy (s : Spin R.P S.P f.h k η)
    (book : b.Ready d) (hk : 0 ≤ k)
    (z : ℍ) (A) :
    (S.sound d z).mass ((pipe d f).obj A) ≤
      b.spinHeavy z * k * (R.sound d z).mass A := by
  unfold Book.spinHeavy
  rw [mul_assoc, mul_assoc, mul_left_comm (b.rates.eval z 1) k]
  apply recover_mass (book S).budget.toBoxes z zero_lt_one zero_lt_one
    (mul_nonneg hk (mul_nonneg (b.rates.eval_pos ..).le ((R.sound d z).mass_nonneg _)))
  intro u hu
  rw [sub_zero] at hu
  change S.P.mass ((tap ..).obj _) ≤ _
  rw [S.P.mass_iso (objPipeTap ..)]
  exact (s.mass _).trans (mul_le_mul_of_nonneg_left ((book R).budget.eval z hu.le A) hk)


lemma Spin.crank [ComparisonAPI] (s : Spin R.P S.P f.h k η)
    (book : b.Ready d) (hk : 0 ≤ k) (hn : 0 ≤ η)
    (z : ℍ) :
    Spin (R.sound d z) (S.sound d z) (pipe d f).h
      (b.spinHeavy z * k) (b.spinLight d z * η) := by
  have reach := reach_post (Probe.model (one d) ⟨_,R.full⟩).toView
    (Probe.model _ ⟨_,S.full⟩) f.rep (fun _ _ h => s.lower h) (fun _ _ h => s.upper h)
    ⟨k,s.mass⟩ (here_mem z)
  refine ⟨(pipe ..).exact, ?_, ?_, heavy s book hk z, Sweep.charge s book hn z⟩
  · intro p v h q l
    obtain ⟨a,qa,ap⟩ := exists_between (show q+1/128 < p by linarith)
    exact (S.sound d z).high_iso ((S.sound d z).high_mono
      (reach.high (h ap)) (by linarith)) ((pipeRep d f).symm.app v)
  · intro p v h
    exact (S.sound d z).low_iso (reach.low h) ((pipeRep d f).symm.app v)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
