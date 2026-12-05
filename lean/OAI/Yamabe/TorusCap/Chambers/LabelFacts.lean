module

public import OAI.Yamabe.TorusCap.Chambers.Labels
public import OAI.Yamabe.Monopole.TorusTorsion

namespace OAI

/-!
# Arithmetic properties of labels: grid membership and matter non-resonance
-/

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

variable {t : TorusAngles}

public theorem active₂_simple (i : Fin 3) : active₂ i.castSucc = 1/4 := by
  fin_cases i <;> rfl

public theorem active₃_simple (i : Fin 3) : active₃ i.castSucc = 1/6 := by
  fin_cases i <;> rfl

public theorem active₂_mem : active₂ ∈ labels₂ :=
  Set.mem_insert _ _

public theorem active₃_mem : active₃ ∈ labels₃ :=
  ⟨fun i => Or.inl (active₃_simple i), Or.inr (Or.inl rfl)⟩

public theorem labels₂_subset : labels₂ ⊆ grid := by
  rintro t (rfl | h)
  · refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · rw [active₂_simple]; norm_num
    · change (0 : ℝ) ∈ Set.Icc _ _
      norm_num
    · induction i using Fin.lastCases with
      | last => exact ⟨0, show (12 : ℝ)*0 = _ by norm_num⟩
      | cast i => rw [active₂_simple]; exact ⟨3, by norm_num⟩
  · exact h.1

public theorem labels₃_subset : labels₃ ⊆ grid := by
  intro t h
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · rcases h.1 i with e|e <;> rw [e] <;> norm_num
  · rcases h.2 with e|e|e <;> rw [e] <;> norm_num
  · induction i using Fin.lastCases with
    | last =>
      change ∃ n : ℤ, 12 * t 3 = n
      rcases h.2 with e|e|e <;> rw [e]
      · exact ⟨-4, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨4, by norm_num⟩
    | cast i =>
      rcases h.1 i with e|e <;> rw [e]
      · exact ⟨2, by norm_num⟩
      · exact ⟨6, by norm_num⟩

/-! ## Half-turn powers -/

public theorem labels₃_half_simple (ht : t ∈ labels₃) (i : Fin 3) :
    ∃ n : ℤ, 3 * t i.castSucc = n + (1/2 : ℝ) := by
  rcases ht.1 i with h|h <;> rw [h]
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

public theorem labels₃_integral_last (ht : t ∈ labels₃) : ∃ n : ℤ, 3 * t 3 = n := by
  rcases ht.2 with h|h|h <;> rw [h]
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

private theorem coeff_odd (w : Weight) :
    (w.coeff 0 + w.coeff 1 + w.coeff 2) % 2 = 1 := by
  rcases w with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private theorem eval_expand (w : Weight) (t : TorusAngles) :
    w.eval t = w.coeff 0 * t 0 + w.coeff 1 * t 1 + w.coeff 2 * t 2 + w.coeff 3 * t 3 := by
  simp [Weight.eval, TorusAngles.pairing, Fin.sum_univ_four]

private theorem half_eval (p : ℝ)
    (hs : ∀ i : Fin 3, ∃ n : ℤ, p * t i.castSucc = n + (1/2 : ℝ))
    (hl : ∃ n : ℤ, p * t 3 = n)
    (w : Weight) : ∃ n : ℤ, p * w.eval t = n + (1/2 : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w.coeff 0 + w.coeff 1 + w.coeff 2 = 2*k + 1 :=
    ⟨(w.coeff 0 + w.coeff 1 + w.coeff 2) / 2, by have := coeff_odd w; omega⟩
  have hk' := congrArg (Int.cast (R := ℝ)) hk
  push_cast at hk'
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  obtain ⟨c, hc⟩ := hs 2
  obtain ⟨d, hd⟩ := hl
  change p * t 0 = _ at ha
  change p * t 1 = _ at hb
  change p * t 2 = _ at hc
  use w.coeff 0*a + w.coeff 1*b + w.coeff 2*c + w.coeff 3*d + k
  rw [eval_expand]
  push_cast
  linear_combination
    (w.coeff 0 : ℝ)*ha + (w.coeff 1 : ℝ)*hb + (w.coeff 2 : ℝ)*hc +
    (w.coeff 3 : ℝ)*hd + hk'/2

public theorem labels₂_half_eval (ht : t ∈ labels₂) (w : Weight) :
    ∃ n : ℤ, 2 * w.eval t = n + (1/2 : ℝ) := by
  rcases ht with rfl|h
  · refine half_eval 2 (fun i => ⟨0, ?_⟩) ⟨0, ?_⟩ w
    · rw [active₂_simple]; norm_num
    · change (2 : ℝ) * 0 = _
      norm_num
  · exact h.2.2 w

public theorem labels₃_half_eval (ht : t ∈ labels₃) (w : Weight) :
    ∃ n : ℤ, 3 * w.eval t = n + (1/2 : ℝ) :=
  half_eval 3 (labels₃_half_simple ht) (labels₃_integral_last ht) w

/-! ## Non-resonance -/

private theorem nonresonant_of_half_integer (p : ℤ)
    (h : ∀ w : Weight, ∃ n : ℤ, p * w.eval t = n + (1/2 : ℝ)) : t.res = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨k, hk⟩ := TorusAngles.mem_res.mp hw
  obtain ⟨n, hn⟩ := h w
  rw [hk] at hn
  have e : (2 : ℝ) * (p*k) = 2*n + 1 := by linarith only [hn]
  have e' : 2 * (p*k) = 2*n + 1 := by exact_mod_cast e
  omega

public theorem res_labels₂ (ht : t ∈ labels₂) : t.res = ∅ := by
  apply nonresonant_of_half_integer 2
  norm_cast
  exact labels₂_half_eval ht

public theorem res_labels₃ (ht : t ∈ labels₃) : t.res = ∅ := by
  apply nonresonant_of_half_integer 3
  norm_cast
  exact labels₃_half_eval ht

private theorem roots_eq_empty
    (h : ∀ i : Fin 3, t i.castSucc ∈ Set.Ioo 0 (1/2)) : t.roots = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨n, hn⟩ := TorusAngles.mem_roots.mp hi
  have hl : (0 : ℝ) < n := by linarith only [(h i).1, hn]
  have hr : (n : ℝ) < 1 := by linarith only [(h i).2, hn]
  norm_cast at hl hr
  omega

public theorem roots_active₂ : active₂.roots = ∅ := by
  apply roots_eq_empty
  intro i
  rw [active₂_simple]
  norm_num

public theorem roots_active₃ : active₃.roots = ∅ := by
  apply roots_eq_empty
  intro i
  rw [active₃_simple]
  norm_num

end Yamabe.TorusCap.Chambers

end OAI
