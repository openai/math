module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShellWarp
public import OAI.NumberTheory.Langlands.LatticeModifications.Messages
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink

/-!
# Resolution bounds for messages without kicks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Compression

variable {ι : Type} [Fintype ι] (t : Tuner)

lemma focus_fine {M : Lab finiteKit} {z : Msg ι Unit M} {σ W ε : ℝ}
    (hs : 0 < σ) (he : z.σ = fun _ ↦ σ) (hw : 0 < W)
    (hf : (t.width ι).Fine (fun i ↦ W⁻¹ • (z.m i).1) ε) (hd : ε ≤ 1) :
    z.Focus ((t.width ι).C + 1) (σ / W) := by
  refine ⟨_, hs, he, ?_⟩
  let := Fintype.ofFinite M
  have hf' : (FinLaw.unif M).expect (fun i ↦ ‖W⁻¹ • (z.m i).1‖) ≤ (t.width ι).C + 1 := by
    apply le_trans _ (add_le_add (le_refl _) hd)
    simpa [FinLaw.expect_unif, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
      Nat.card_eq_fintype_card] using
      (t.width ι).mean_le hf
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw),
    FinLaw.expect_const_mul] at hf'
  rw [div_eq_mul_inv]
  linear_combination σ * hf'

namespace Rates.Ink

variable (ι)

lemma focus {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    (msg t ι s k).Focus ((t.width ι).C + 1) (resolution s k) := by
  have he : resolution s k = blur s k / width s k :=
    (mul_div_cancel_right₀ _ (width_pos s k).ne').symm
  rw [he]
  exact focus_fine t (blur_pos ..) rfl (width_pos ..)
    (Sample.fine t ι _ _ _ (width_pos ..) (by linarith)) (exp_le_one_iff.mpr (by linarith))

end Rates.Ink

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c} {m : Micro}
  {l : m.Leaf} {r : h.Row m l}

lemma Chassis.focus (ht : t.Fits m (h.Axis m l r))
    (hk : h.kick m l r = 0) {σ : ℝ} (hs : 0 < σ) (he : h.blur m l r = fun _ ↦ σ) :
    (h.msg t m l r).Focus ((t.width (h.Axis m l r)).C + 1) (σ / m.bandwidth) := by
  refine focus_fine t hs he m.bandwidth_pos (ε := exp (-(m.lg ^ 102))) ?_
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h0 := (t.width _).pad (t.sample_spec m _ ht).1 Bool
  have h1 := (t.width _).equiv h0 (Equiv.prodComm Bool m.sampleLab)
  simpa only [msg, hk, neg_zero, ite_self, add_zero, Tuner.base,
    inv_smul_smul₀ m.bandwidth_pos.ne'] using! h1

end OAI.NumberTheory.Langlands.LatticeModifications
