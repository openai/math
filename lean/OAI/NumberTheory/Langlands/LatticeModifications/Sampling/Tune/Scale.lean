module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

/-!
# Normalized coordinates in residual scale regime
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open Wall

variable {R : Roster}

def FitsScales (F : FieldOver R.toGround) : Prop :=
  ∀ {S : Shape R} (N : Precision S)
    (t : unitBall F.K), ‖t‖ ∈ Set.Ioo 0 1 →
    ∀ H : ℝ, ∃ B : ℕ,
    ∀ (s : unitBall F.K), ‖s‖ ∈ Set.Ioo 0 1 →
    ∀ (q : S.Panel → unitBall F.K), (∀ i, ‖q i‖ < 1) →
      (∀ i, ‖q i‖ ≤ ‖s‖ ^ B) → (∀ i, N i = none → q i = 0) →
      ∃ (σ : F.K ≃ₐ[R.k] F.K)
        (s' : unitBall F.K) (q' : S.Panel → unitBall F.K)
        (hq' : ∀ i, ‖q' i‖ < 1),
        (∀ x, ‖σ x‖ = ‖x‖ ^ (Real.log ‖t‖ / Real.log ‖s‖)) ∧
        σ s = s' ∧ (∀ i, σ (q i) = q' i) ∧
        ‖s'‖ = ‖t‖ ∧ 0 < -Real.log ‖s'‖ ∧
        (∃ e, (Scene.standard S F q' hq').At ((0 : Trait S).offset N s' e)) ∧
        ‖s' - t‖ ≤ Real.exp (-H) ∧
        (Scene.residual S F).TagsNear (Scene.standard S F q' hq') H

private lemma fits (F : FieldOver R.toGround)
    (h : ∀ s t : unitBall F.K, ‖s‖ ∈ Set.Ioo 0 1 → ‖t‖ ∈ Set.Ioo 0 1 →
      ∀ ε : ℝ, 0 < ε → ∃ σ : F.K ≃ₐ[R.k] F.K,
        (∀ x, ‖σ x‖ = ‖x‖ ^ (Real.log ‖t‖ / Real.log ‖s‖)) ∧ dist (σ s) (t : F.K) < ε) :
    FitsScales (R := R) F := by
  intro S N t ht H
  obtain ⟨B, hB⟩ := residual_budget (F := F) N ht.1 ht.2 H
  refine ⟨B, fun s hs q hq bound h0 => ?_⟩
  obtain ⟨σ, hσ, gσ⟩ := h s t hs ht _ (Real.exp_pos (-H))
  have a := Real.log_neg hs.1 hs.2
  have b := Real.log_neg ht.1 ht.2
  have g := div_pos_of_neg_of_neg b a
  have E : ‖σ s‖ = ‖t‖ := by
    rw [hσ]
    change ‖s‖ ^ _ = _
    rw [Real.rpow_def_of_pos hs.1, mul_div_cancel₀ _ a.ne, Real.exp_log ht.1]
  have G (i) : ‖σ (q i)‖ < 1 := by
    rw [hσ]
    exact Real.rpow_lt_one (norm_nonneg _) (hq i) g
  let s' : unitBall F.K := ⟨_, E.trans_le ht.2.le⟩
  let q' := fun i => (⟨_, (G i).le⟩ : unitBall F.K)
  have K := hB s' E q' G
  have b' (i) : ‖q' i‖ ≤ ‖t‖ ^ B := by
    change ‖σ (q i)‖ ≤ _
    rw [← E, ← norm_pow, ← map_pow, hσ, hσ, norm_pow]
    exact Real.rpow_le_rpow (norm_nonneg _) (bound i) g.le
  have z (i) (hi : N i = none) : q' i = 0 := by ext; simp [q', h0 i hi]
  obtain ⟨k, l⟩ := K b' z
  have E : ‖s'‖ = ‖t‖ := E
  rw [dist_eq_norm] at gσ
  exact ⟨σ, s', q', G, hσ, rfl, fun _ => rfl, E, E.symm ▸ neg_pos.mpr b, k, gσ.le, l⟩

theorem tilt_fits (e : R.k ≃+* resField (Tilt R.p (Cp R.p))) :
    FitsScales (R := R) (tiltField R.toGround e) :=
  fits _ fun _ _ hs ht _ he => tilt_change_scale _ e hs ht he

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune
