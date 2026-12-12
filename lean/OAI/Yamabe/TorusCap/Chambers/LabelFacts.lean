module

public import OAI.Yamabe.TorusCap.Chambers.Labels
public import OAI.Yamabe.Monopole.TorusTorsion
import OAI.Yamabe.TorusCap.Chambers.HalfTurnLattice

/-!
# Arithmetic properties of labels

Every label here gives a half-turn for every matter weight upon multiplication
by the filling multiplicity. Only for active labels do we need
to verify this; for all others it is stipulated by definition.

In particular no weight is resonant at the label. Furthermore the active labels
also avoid adjoint root resonance.
-/

namespace OAI

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

variable {t : TorusAngles}

public theorem active₂_simple (i : Fin 3) : active₂ i.castSucc = 1 / 4 := by
  fin_cases i <;> rfl

public theorem active₂_mem : active₂ ∈ labels₂ :=
  Set.mem_insert _ _

public theorem labels₂_subset : labels₂ ⊆ grid := by
  rintro t (rfl | h)
  · refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · rw [active₂_simple]; norm_num
    · change (0 : ℝ) ∈ Set.Icc _ _
      norm_num
    · induction i using Fin.lastCases with
      | last => exact ⟨0, show (12 : ℝ) * 0 = _ by norm_num⟩
      | cast i => rw [active₂_simple]; exact ⟨3, by norm_num⟩
  · exact h.1

public theorem labels₂_half_eval (ht : t ∈ labels₂) (w : Weight) :
    ∃ n : ℤ, 2 * w.eval t = n + (1 / 2 : ℝ) := by
  rcases ht with rfl | h
  · have h := HalfTurnLattice.characterConstraint_active (show 0 < 2 by decide) w
    norm_num at h
    exact h
  · exact h.2.2 w

public theorem activeNew_simple (k : ℕ) (i : Fin 3) :
    activeNew k i.castSucc = 1 / (2 * (Slope.new k).multiplicity) := by
  fin_cases i <;> rfl

public theorem activeNew_bounds (k : ℕ) :
    1 / (2 * ((Slope.new k).multiplicity : ℝ)) ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  have hp : (3 : ℝ) ≤ (Slope.new k).multiplicity := by exact_mod_cast HalfTurnLattice.p_ge_three k
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

public theorem activeNew_mem (k : ℕ) : activeNew k ∈ labelsNew k := by
  have h := activeNew_bounds k
  have h' : 1 / (2 * ((Slope.new k).multiplicity : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨h.1.le, h.2.le.trans (by norm_num)⟩
  refine ⟨smallBox_iff.mpr ⟨h', h', ⟨h.1.le, h.2.le⟩, ?_⟩, HalfTurnLattice.characterConstraint_active (HalfTurnLattice.p_pos k)⟩
  change |(0 : ℝ)| ≤ _
  norm_num

public theorem strict_labelsNew {k : ℕ} (ht : t ∈ labelsNew k) :
    t 2 < 1 / 4 ∧ |t 3| < 1 / 4 :=
  HalfTurnLattice.strict ht

public theorem finite_labelsNew (k : ℕ) : (labelsNew k).Finite := by
  rw [HalfTurnLattice.labelsNew_image]
  exact (HalfTurnLattice.finite_label _).image _

/-! ## Non-resonance -/

private theorem nonresonant_of_half_integer (p : ℤ)
    (h : ∀ w : Weight, ∃ n : ℤ, p * w.eval t = n + (1 / 2 : ℝ)) : t.res = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨k, hk⟩ := TorusAngles.mem_res.mp hw
  obtain ⟨n, hn⟩ := h w
  rw [hk] at hn
  have e : (2 : ℝ) * (p * k) = 2 * n + 1 := by linarith only [hn]
  have e' : 2 * (p * k) = 2 * n + 1 := by exact_mod_cast e
  omega

public theorem res_labels₂ (ht : t ∈ labels₂) : t.res = ∅ := by
  apply nonresonant_of_half_integer 2
  norm_cast
  exact labels₂_half_eval ht

public theorem res_labelsNew {k : ℕ} (ht : t ∈ labelsNew k) : t.res = ∅ := by
  apply nonresonant_of_half_integer (Slope.new k).multiplicity
  push_cast
  exact ht.2

public theorem notMem_roots {i : Fin 3}
    (h : t i.castSucc ∈ Set.Ioo 0 (1 / 2)) : i ∉ t.roots := by
  intro hi
  obtain ⟨n, hn⟩ := TorusAngles.mem_roots.mp hi
  have hl : (0 : ℝ) < n := by linarith only [h.1, hn]
  have hr : (n : ℝ) < 1 := by linarith only [h.2, hn]
  norm_cast at hl hr
  omega

public theorem roots_active₂ : active₂.roots = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun i => notMem_roots ?_)
  rw [active₂_simple]
  norm_num

public theorem roots_activeNew (k : ℕ) : (activeNew k).roots = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun i => notMem_roots ?_)
  rw [activeNew_simple]
  exact ⟨(activeNew_bounds k).1, (activeNew_bounds k).2.trans (by norm_num)⟩

/-! ## Active ray -/

private theorem degreeCoefficient_ray (x : ℝ) (h : 0 < x) (hx : x ≤ 1 / 4) :
    degreeCoefficient ![x, x, x, 0] = 1 := by
  have hl : NonzeroChamber ![x, x, x, 0] := by
    dsimp [NonzeroChamber]
    rw [abs_zero]
    exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩
  simp [degreeCoefficient, hl, not_lt_of_ge h.le]

public theorem degreeCoefficient_active₂ : degreeCoefficient active₂ = 1 :=
    degreeCoefficient_ray _ (by norm_num) le_rfl

public theorem degreeCoefficient_activeNew (k : ℕ) : degreeCoefficient (activeNew k) = 1 :=
  degreeCoefficient_ray _ (activeNew_bounds k).1 (activeNew_bounds k).2.le

end Yamabe.TorusCap.Chambers

end OAI
