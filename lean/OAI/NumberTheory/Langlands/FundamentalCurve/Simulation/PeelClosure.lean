module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Peel
import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof.PeelProbe
import OAI.LinearAlgebra.Langlands.BinaryPolar

/-!
# Proof of the peeling bound

Binary polarization amplifies cheap probes to nearly successful
ones; this contradicts exhaustion.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open LinearAlgebra.Langlands

open PeelProof
open Filter

variable {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
  {i : TFun C D} {I : C → Type} {o : Ops I} {t : Truth i o}
  {F : Filter (Sim I)} {region : Set (Size I)}

private def Test (t : Truth i o) (F : Filter (Sim I)) (region : Set (Size I))
    (j : Bench i o) (p cost : ℝ) : Prop :=
  ∃ (X : C) (x k : I X) (V : D) (q : Mor (i X) V),
    Probe t F region x k q p ∧ cost = loss j q x / len D V

private lemma polar (m : Mimic t F) (worlds : ∀ s ∈ region, Possible o s)
    (j : Bench i o) :
    BinaryPolar (Test t F region j) where
  nonneg := by rintro _ _ ⟨_, _, _, _, _, r, _⟩; exact r.lo
  le_one := by rintro _ _ ⟨_, _, _, _, _, r, _⟩; exact r.hi
  step := by
    rintro p _ ⟨X, x, k, V, q, r, rfl⟩
    refine ⟨_, _, ⟨_, _, _, _, _, r.step m worlds false, rfl⟩,
      ⟨_, _, _, _, _, r.step m worlds true, rfl⟩, ?_⟩
    rw [len_tObj, ← add_div, ← add_div, ← div_div]
    apply div_le_div_of_nonneg_right _ r.pos.le
    rw [div_le_iff₀ r.pos, add_mul]
    exact square_loss r.epi j x

public theorem Peel.proved : Peel where
  bound := by
    intro C D _ _ _ _ _ _ _ _ i I o region t j X x p hc c approx d fill worlds hp lo hi
    obtain ⟨F, _, _, m⟩ := can_mimic hc c approx
    by_contra! bad
    have ps := lt_of_le_of_lt ((len D).sb_nonneg _) bad
    have a : 0 < len D j.H := by
      rcases ((len D).nonneg j.H).eq_or_lt with h|h
      · simp [← h] at ps
      · exact h
    have b : 0 < len D (t.cut x).quot := by
      rcases ((len D).nonneg (t.cut x).quot).eq_or_lt with h|h
      · simp [← h] at ps
      · exact h
    -- Initial strict advantage.
    let cost := loss j (t.cut x).proj x / len D (t.cut x).quot
    have start : Test t F region j p cost :=
      ⟨_, _, _, _, _, Probe.start m hp lo.le hi b, rfl⟩
    have strict : cost < len D j.H/4 * p := by
      unfold cost loss
      rw [div_lt_iff₀ b]
      linarith only [bad]
    -- Polarize.
    refine exhaust m d fill a (fun δ hδ => ?_)
    have cheap : ∀ {p cost}, Test t F region j p cost → -cost ≤ 0 * p := by
      rintro _ _ ⟨_, _, _, _, _, r, rfl⟩
      rw [zero_mul, neg_nonpos]
      exact div_nonneg ((len D).sb_nonneg _) r.pos.le
    obtain ⟨_, _, ⟨_, _, _, _, _, r, rfl⟩, high, win⟩ :=
      (polar m worlds j).approach cheap start strict hδ
    exact ⟨_, _, _, _, _, _, r, high.le, (div_le_iff₀ r.pos).mp
      (win.le.trans (mul_le_of_le_one_right (by positivity) r.hi))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
