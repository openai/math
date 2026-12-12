module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.AuxiliaryEstimates

/-!
# Ultrafilter growth scales

A scale indexed by an ultrafilter tends to infinity and is at least two
everywhere. A positive margin below 1/10000 is carried by the scale for the
estimates. A sequence has power growth of order at most d when every larger
exponent eventually bounds its norm. Taking d = 0 gives subpower growth.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-- Index the proof along an ultrafilter. -/
structure GrowthScale (I : Type := ℕ) where
  U : Ultrafilter I
  k : I → ℝ
  k_large (i) : 2 ≤ k i
  grows : Tendsto k U atTop
  a : ℝ
  a_pos : 0 < a
  a_lt : a < (1/10000 : ℝ)

namespace GrowthScale

variable {I : Type} (C : GrowthScale I)

lemma k_pos (i) : 0 < C.k i := zero_lt_two.trans_le (C.k_large i)
lemma one_lt_k (i) : 1 < C.k i := one_lt_two.trans_le (C.k_large i)

/-- Thermal/logarithmic profile analysis often rescales by log k. -/
def lk (i : I) : ℝ := Real.log (C.k i)

lemma lk_pos (i) : 0 < C.lk i := Real.log_pos (C.one_lt_k i)

/-- Corresponding ramp; `ramp.log` is the log-scale. -/
def ramp : LogScale C.U := ⟨C.k, C.grows⟩

lemma lk_grows : Tendsto C.lk C.U atTop := C.ramp.log.grows

/-- Reindex the clock along a map respecting ultrafilters. -/
def along {J : Type} {V : Ultrafilter J} (j : J → I)
    (h : Tendsto j V C.U) : GrowthScale J where
  U := V
  k := C.k ∘ j
  k_large _ := C.k_large _
  grows := C.grows.comp h
  a := C.a
  a_pos := C.a_pos
  a_lt := C.a_lt

variable {A : Type*} [Norm A]

/-- At most power growth of order d+o(1). -/
def Rate (f : I → A) (d : ℝ) : Prop :=
  ∀ e : ℝ, d < e → ∀ᶠ i in C.U, ‖f i‖ ≤ C.k i ^ e

/-- Subpower growth. -/
abbrev Sub (f : I → A) := C.Rate f 0

/-- At most polynomial growth. -/
def Poly (f : I → A) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in C.U, ‖f i‖ ≤ C.k i ^ d

lemma rate_iff (f : I → A) (d : ℝ) :
    C.Rate f d ↔ ∀ e : ℝ, d < e → C.ramp.log.Bound (seqGerm C.U f) e := by
  simp_rw [LogScale.bound_log]
  rfl

lemma sub_iff (f : I → A) :
    C.Sub f ↔ C.ramp.log.Sub (seqGerm C.U f) :=
  (C.ramp.sub_log _).symm

lemma poly_iff (f : I → A) :
    C.Poly f ↔ C.ramp.log.Mild (seqGerm C.U f) := by
  change _ ↔ ∃ d : ℝ, 0 < d ∧ C.ramp.log.Bound (seqGerm C.U f) d
  simp_rw [LogScale.bound_log]
  rfl

variable {C} {f : I → A} {d e : ℝ}

lemma Rate.mono (h : C.Rate f d) (hde : d ≤ e) : C.Rate f e :=
  fun _ hc ↦ h _ (hde.trans_lt hc)

lemma Rate.poly (h : C.Rate f d) : C.Poly f := by
  obtain ⟨e, he⟩ := exists_gt (max d 0)
  exact ⟨e, (lt_of_le_of_lt (le_max_right ..) he), h _ (lt_of_le_of_lt (le_max_left ..) he)⟩

lemma rate_of (h : ∀ᶠ i in C.U, ‖f i‖ ≤ C.k i ^ d) : C.Rate f d :=
  fun _ he ↦ h.mono fun i hi ↦ hi.trans <| Real.rpow_le_rpow_of_exponent_le (C.one_lt_k i).le he.le

lemma Poly.rate (h : C.Poly f) : ∃ d : ℝ, 0 < d ∧ C.Rate f d := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, rate_of h⟩

end GrowthScale
end OAI.NumberTheory.Transcendence.PadicSchanuel
