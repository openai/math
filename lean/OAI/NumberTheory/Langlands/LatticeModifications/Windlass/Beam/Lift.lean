module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Cell

/-!
# Change-of-frame matrices for an intermediate lattice

A stage with exponent vector m means the frame is scaled on the
right by the diagonal with entries t^(-mᵢ). Thus an adapted source
change of frame acts at that stage by a specific conjugate; this is
what we check for integrality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

namespace Beam

open Step Step.Edge Gauge _root_.Matrix

variable {n : ℕ} {E I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]
  {w : Weights n E I} {C : Cell} (B : Beam w C) (s : Stroke n E)

/-- The stage is preserved by every edge element. -/
def Stable (m : I → ℤ) : Prop :=
  ∀ (x : s.step.Edge C.t) (i j : I),
    C.pow (m i - m j) * C.ι (B.whole (src x) i j) ∈ C.ι.range

lemma stable_zero : B.Stable s 0 := by
  intro x i j
  simp only [Pi.zero_apply, sub_self, C.pow_zero, one_mul]
  exact ⟨_, rfl⟩

lemma stable_span : B.Stable s (s.span w) := by
  intro x i j
  rw [B.across]
  exact ⟨_, rfl⟩

variable {B s} {m n' : I → ℤ}

lemma Stable.shift (h : B.Stable s m) (a : ℤ) : B.Stable s (fun i => m i + a) := by
  intro x i j
  simpa using h x i j

lemma Stable.max (hm : B.Stable s m) (hn : B.Stable s n') :
    B.Stable s (fun i => max (m i) (n' i)) := by
  intro x i j
  dsimp only
  rcases le_total (n' j) (m j) with h | h
  · rw [max_eq_left h, ← sub_add_sub_cancel _ (m i), C.pow_add, mul_assoc]
    exact mul_mem (C.pow_mem (sub_nonneg.mpr (le_max_left ..))) (hm x i j)
  · rw [max_eq_right h, ← sub_add_sub_cancel _ (n' i), C.pow_add, mul_assoc]
    exact mul_mem (C.pow_mem (sub_nonneg.mpr (le_max_right ..))) (hn x i j)

namespace Stable

variable (h : B.Stable s m)

def coeff (h : B.Stable s m) (x : s.step.Edge C.t) : Matrix I I C.A :=
  .of fun i j => Classical.choose (h x i j)

lemma coeff_eq (x : s.step.Edge C.t) (i j : I) :
    C.ι (h.coeff x i j) =
      C.pow (m i - m j) * C.ι (B.whole (src x) i j) :=
  Classical.choose_spec (h x i j)

lemma coeff_one : h.coeff 1 = 1 := by
  ext i j
  apply C.inj
  rw [coeff_eq, map_one, map_one]
  by_cases hij : i = j <;> simp [one_apply, hij]

lemma coeff_mul (x y : s.step.Edge C.t) :
    h.coeff (x * y) = h.coeff x * h.coeff y := by
  ext i j
  apply C.inj
  rw [coeff_eq, map_mul, map_mul, mul_apply, mul_apply,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, coeff_eq, coeff_eq,
    mul_mul_mul_comm (C.pow (m i - m k)), ← C.pow_add, sub_add_sub_cancel]

/-- The integral change of frame. -/
def gauge (h : B.Stable s m) : s.step.Edge C.t →* Matrix I I C.A where
  toFun := h.coeff
  map_mul' := h.coeff_mul
  map_one' := h.coeff_one

lemma gauge_eq (x : s.step.Edge C.t) (i j : I) :
    C.ι (h.gauge x i j) =
      C.pow (m i - m j) * C.ι (B.whole (src x) i j) :=
  h.coeff_eq ..

lemma gauge_peg (e : E) (k : Fin n) (u : C.Aˣ) :
    h.gauge (screw s.step C.t e k u) =
      diagonal (fun i => (u ^ w i e k).val) := by
  ext i j
  apply C.inj
  rw [gauge_eq, src_screw, B.whole_peg]
  by_cases hij : i = j <;> simp [hij]

end Stable

end Beam

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
