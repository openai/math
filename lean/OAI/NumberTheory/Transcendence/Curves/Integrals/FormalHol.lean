module

public import Mathlib.RingTheory.Flat.Basic

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal holonomy

The formal solution `H` of

`dH/dz = (∑_a e_a ω_a) H,    H(0)=1`

for given Taylor expansions `ω_a`: by repeated integration of formal series,
one word at a time. Leftmost letter is outermost integration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries

variable {K L α : Type*} [Field K] [Field L]

/-- Primitive with vanishing constant term. -/
def prim (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)

lemma constantCoeff_prim (f : K⟦X⟧) : constantCoeff (prim f) = 0 := by
  simp [prim]

lemma coeff_succ_prim (f : K⟦X⟧) (n : ℕ) : coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..

lemma derivative_prim [CharZero K] (f : K⟦X⟧) : PowerSeries.derivative (prim f) = f := by
  ext n; rw [coeff_derivative, coeff_succ_prim, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

lemma map_prim (φ : K →+* L) (f : K⟦X⟧) : map φ (prim f) = prim (map φ f) := by
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim, coeff_map]

/-- Individual word. -/
def word (ω : α → K⟦X⟧) : List α → K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)

/-- Formal holonomy at word cutoff `n`. -/
def frame (n : ℕ) (ω : α → K⟦X⟧) : TWords K⟦X⟧ α n := Series.of (word ω)

variable (n : ℕ) (ω : α → K⟦X⟧)

lemma map_word (φ : K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, map_prim, ih]

lemma map_frame (φ : K →+* L) :
    Series.map (map φ) (frame n ω) = frame n (map φ ∘ ω) := by
  ext l hl
  simp [frame, Series.of_apply _ hl, map_word]

lemma frame_apply {l : List α} (h : l.length ≤ n) : frame n ω l = word ω l :=
  Series.of_apply _ h

lemma frame_nil : frame n ω [] = 1 := by
  simp [frame, word]

lemma aug_frame : Series.aug (frame n ω) = 1 := frame_nil n ω

lemma frame_cons (a) {l : List α} (h : l.length < n) :
    frame n ω (a::l) = prim (ω a * frame n ω l) := by
  rw [frame_apply _ _ h, frame_apply _ _ h.le, word]

lemma constantCoeff_frame :
    Series.map constantCoeff (frame n ω) = 1 := by
  ext l hl
  rw [Series.map_apply, Series.one_apply, frame_apply _ _ hl]
  cases l <;> simp [word, constantCoeff_prim]

variable {n}

structure Flat (H : TWords K⟦X⟧ α n) : Prop where
  deriv_nil : PowerSeries.derivative (H []) = 0
  deriv_cons (a) (l : List α) (hl : l.length < n) :
    PowerSeries.derivative (H (a :: l)) = ω a * H l

lemma flat_frame [CharZero K] : Flat ω (frame n ω) where
  deriv_nil := by simp [frame_nil]
  deriv_cons _ _ hl := by rw [frame_cons _ _ _ hl, derivative_prim]

variable {ω} {H H' : TWords K⟦X⟧ α n}

lemma Flat.mul_right (h : Flat ω H) (v : TWords K α n) :
    Flat ω (H * Series.map C v) where
  deriv_nil := by simp [Derivation.leibniz, h.deriv_nil]
  deriv_cons a l hl := by
    rw [Series.mul_apply H _ (l := a :: l) hl, Series.sum_splits_cons,
      Series.mul_apply H _ hl.le, Finset.mul_sum]
    simp only [Series.map_apply, map_add, map_sum, Derivation.leibniz, h.deriv_nil,
      derivative_C, smul_eq_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have := Series.split_lengths hp
    rw [h.deriv_cons _ _ (by omega), mul_comm, mul_assoc]

variable [CharZero K]

lemma Flat.unique (h : Flat ω H) (h' : Flat ω H')
    (h₀ : Series.map constantCoeff H = Series.map constantCoeff H') :
    H = H' := by
  have hc l : constantCoeff (H l) = constantCoeff (H' l) := by
    simpa using congrArg (fun f => Series.get f l) h₀
  apply Series.ext
  intro l hl
  induction l with
  | nil => exact derivative.ext (h.deriv_nil.trans h'.deriv_nil.symm) (hc _)
  | cons a l ih =>
    change l.length < n at hl
    refine derivative.ext ?_ (hc _)
    rw [h.deriv_cons _ _ hl, h'.deriv_cons _ _ hl, ih hl.le]

lemma Flat.eq_frame (h : Flat ω H)
    (h₀ : Series.map constantCoeff H = 1) : H = frame n ω :=
  h.unique (flat_frame _) (h₀.trans (constantCoeff_frame ..).symm)

lemma Flat.factor (h : Flat ω H) :
    H = frame n ω * Series.map C (Series.map constantCoeff H) := by
  refine h.unique ((flat_frame _).mul_right _) ?_
  rw [map_mul, constantCoeff_frame, one_mul]
  ext l hl
  simp

end OAI.NumberTheory.Transcendence.Curves.FormalHol
