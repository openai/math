module

public import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Complete

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Contraction principle -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth

open Gauge

variable {n : ℕ} {E R : Type} [CommRing R] {I : ℝ → Ideal R}
  {p s : ℝ}

/-- Contraction on a closed ball of gauges. -/
lemma fixed (h : CompleteDepth I) (hp : 1 < p) (hs : 0 < s)
    (f : Gauge n E R → Gauge n E R)
    (a : Gauge n E R) (ha : Congr (I s) (f a) a)
    (lip : ∀ x y, Congr (I s) x a → Congr (I s) y a →
      ∀ {t}, s ≤ t → Congr (I t) x y → Congr (I (p*t)) (f x) (f y)) :
    ∃! b, Congr (I s) b a ∧ f b = b := by
  let d (m : ℕ) := p^m*s
  have d0 : d 0 = s := by simp [d]
  have dm : Monotone d := fun _ _ le =>
    mul_le_mul_of_nonneg_right (pow_right_mono₀ hp.le le) hs.le
  have ds (m) : d (m+1) = p * d m := by simp only [d, pow_succ', mul_assoc]
  have le (m) : s ≤ d m := d0 ▸ dm (Nat.zero_le m)
  have top (t : ℝ) : ∃ m, t ≤ d m :=
    (pow_unbounded_of_one_lt (t/s) hp).imp fun _ hm => (div_le_iff₀ hs).mp hm.le
  have sep {x y : Gauge n E R} (e : ∀ m, Congr (I (d m)) x y) : x = y := by
    apply h.sep_gauge
    intro t _
    obtain ⟨m, hm⟩ := top t
    exact (e m).mono (h.anti hm)
  let x : ℕ → Gauge n E R := Nat.rec a (fun _ y => f y)
  have hx (m) : Congr (I s) (x m) a := by
    induction m with
    | zero => exact .refl ..
    | succ m ih =>
      have := lip _ _ ih (.refl ..) le_rfl ih
      exact (this.mono (h.anti (le_mul_of_one_le_left hs.le hp.le))).trans ha
  have step (m) : Congr (I (d m)) (x (m+1)) (x m) := by
    induction m with
    | zero => rw [d0]; exact ha
    | succ m ih =>
      rw [ds]
      exact lip _ _ (hx (m+1)) (hx m) (le m) ih
  obtain ⟨b, hb⟩ := h.complete_gauge d dm (d0.symm ▸ hs) top x step
  have ba : Congr (I s) b a := d0 ▸ hb 0
  refine ⟨b, ⟨ba, sep fun m => ?_⟩, ?_⟩
  · have t : Congr (I (d (m+1))) (f b) (x (m+1)) := by
      rw [ds]
      exact lip _ _ ba (hx m) (le m) (hb m)
    exact (t.trans (hb _).symm).mono (h.anti (dm (Nat.le_succ m)))
  · rintro c ⟨ca, hc⟩
    apply sep
    intro m
    refine Congr.trans ?_ (hb m).symm
    induction m with
    | zero => rw [d0]; exact ca
    | succ m ih =>
      rw [ds, ← hc]
      exact lip _ _ ca (hx m) (le m) ih

end OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth
