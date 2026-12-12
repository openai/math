module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FormBounds

/-!
# More on speed

Per-generator variant; see also `Frame.disp_chord`.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter NormedSpace OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ENNReal Matrix.Norms.Frobenius Cabin

section

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [Cabin] {t : Therm}
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "X" => ComplexState A t ι
local notation "F" => Matrix ι ι ℂ

lemma streak_bound {x : X} {v : F} {K : ℝ} (k : 0 ≤ K) :
    streak x v ≤ ENNReal.ofReal K ↔ OrbitDisplacementBound x v K := by
  simpa [OrbitDisplacementBound,mul_comm _ K] using!
    rate_le (f := fun s : ℝ => sway x (exp (s • v))) (by simp [sway_one]) k

lemma streak_convex (x y : X) (v : F) (r : unitInterval) :
    streak (chord x y r) v ≤ ENNReal.ofReal (1 - (r : ℝ)) * streak x v +
      ENNReal.ofReal r * streak y v := by
  refine iSup_le fun s => ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_right (le_iSup _ s) _)
    (mul_le_mul_right (le_iSup _ s) _))
  rw [← ENNReal.ofReal_mul (unitInterval.one_minus_nonneg r),
    ← ENNReal.ofReal_mul (unitInterval.nonneg r), ← mul_div_assoc, ← mul_div_assoc,
    (StateSpace.isometry_wire (vet_exp _)).map_chord]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_chord_le ..) (abs_nonneg _)

omit [Digit] [Cabin] in
lemma exp_smul_add (v : F) (s t : ℝ) :
    exp ((s+t) • v) = exp (s • v) * exp (t • v) := by
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl v).smul_left s).smul_right t)

lemma streak_velocity (x : X) (v : F) : Tendsto
    (fun s : ℝ => ENNReal.ofReal (dist (x.wire (exp (s • v))) x / |s|))
    (𝓝[≠] 0) (𝓝 (streak x v)) := by
  apply rate_limit (f := fun s => sway x (exp (s • v)))
  · exact continuous_iff_continuousAt.mpr fun _ =>
      (sway_cont (vet_exp _)).comp (f := fun s : ℝ => exp (s • v)) (MExp.deriv_right v _).continuousAt
  · simp [sway_one]
  · intro s t h
    rcases abs_eq_abs.mp h with rfl|rfl
    · rfl
    · rw [sway, ← (StateSpace.isometry_wire (vet_exp (t • v))).dist_eq,
        ← StateSpace.wire_mul (vet_exp _) (vet_exp _), ← exp_smul_add, add_neg_cancel]
      simp [StateSpace.wire_one,sway,dist_comm]
  · intro s t
    rw [exp_smul_add]
    exact sway_mul (vet_exp _) (vet_exp _)

lemma line_results [A.Spry] : LinesAt (A := A) (t := t) (ι := ι) where
  velocity := streak_velocity
  closed v c := by
    simp only [streak,iSup_le_iff,Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_le ?_ continuous_const
    exact ENNReal.continuous_ofReal.comp
      (((StateSpace.isometry_wire (vet_exp (s • v))).continuous.dist continuous_id).div_const _)
  convex := streak_convex
  preserve x y v c hx hy r := by
    refine (streak_convex x y v r).trans ((add_le_add (mul_le_mul_right hx _)
      (mul_le_mul_right hy _)).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (unitInterval.one_minus_nonneg r) r.2.1]
    simp
  orbit _ _ := ⟨fun h => (formulas.orbit_iff ⟨_,h⟩).mp h, Infinitesimal.orbit⟩
  exp _ _ := orbit_iff.trans (and_congr_right fun h => forall_congr' fun _ =>
    (streak_bound (mul_nonneg h (norm_nonneg _))).symm)

end

theorem Tracks.of_prerequisites [Cabin] : Tracks where
  atA := {
    lines := fun _ => line_results
    su := fun _ _ => ⟨fun h => (formulas.suCap_iff ⟨_,h⟩).mp h, Infinitesimal.suCap⟩
    su_exp := by
      intro x B
      constructor
      · intro h
        exact ⟨h.1,fun v ok => (streak_bound (mul_nonneg h.1 (norm_nonneg _))).mpr
          (((formulas.suCap_iff ⟨_,h⟩).mp h).thrust v ok)⟩
      · rintro ⟨b,g⟩
        exact suCap_thrust_iff.mpr ⟨b,fun v =>
          (streak_bound (mul_nonneg b (norm_nonneg _))).mp (g _ (CyclicCoordinates.exp_valid' v))⟩
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
