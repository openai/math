module

public import OAI.NumberTheory.Langlands.MeanBasic
import Mathlib.Tactic.Ring

/-!
# Scalar frames for joint Jensen tests

One center and a mean on a sample space. No regularity is assumed here.
The admissible scalar shifts form a linear space of functions
that are bounded and harmonic for this test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- One Jensen comparison with shifts. -/
structure JensenTest (Ω : Type*) where
  center : Ω
  source : Mean Ω
  h : Submodule ℝ (Ω → ℝ)
  const_mem (c : ℝ) : (fun _ ↦ c) ∈ h
  bounded {f : Ω → ℝ} : f ∈ h → HasBound f
  harmonic {f : Ω → ℝ} : f ∈ h → source f = f center

namespace JensenTest

variable {Ω : Type*} (J : JensenTest Ω)

/-- An amplitude belonging to the shift space. -/
structure Scale (τ : Ω → ℝ) : Prop where
  mem : τ ∈ J.h
  pos : 0 < τ J.center
  nonneg (s) : 0 ≤ τ s
  le_one (s) : τ s ≤ 1

lemma scale_one : J.Scale 1 :=
  ⟨J.const_mem 1, zero_lt_one, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩

/-! ## Affine shifts -/

/-- Shifts affine in `τ`. -/
def shifts (τ : Ω → ℝ) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | ∃ a b : ℝ, ∀ s, f s = a + b * τ s}
  zero_mem' := ⟨0, 0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨a,b,h⟩ ⟨c,d,k⟩
    exact ⟨a+c, b+d, fun s ↦ by rw [Pi.add_apply, h, k]; ring⟩
  smul_mem' := by
    rintro t f ⟨a,b,h⟩
    exact ⟨t*a, t*b, fun s ↦ by rw [Pi.smul_apply, h, smul_eq_mul]; ring⟩

lemma mem_shifts {τ f : Ω → ℝ} :
    f ∈ shifts τ ↔ ∃ a b : ℝ, ∀ s, f s = a + b * τ s := Iff.rfl

/-- Comparison with shifts affine in one parameter. -/
def affine (c : Ω) (src : Mean Ω) {τ : Ω → ℝ}
    (bd : HasBound τ) (eqn : src τ = τ c) : JensenTest Ω where
  center := c
  source := src
  h := shifts τ
  const_mem k := ⟨k, 0, fun _ ↦ by simp⟩
  bounded := by
    rintro f ⟨a,b,h⟩
    rw [funext h]
    exact (HasBound.const a).add ((HasBound.const b).mul bd)
  harmonic := by
    rintro f ⟨a,b,h⟩
    rw [funext h, Mean.add, Mean.const, Mean.const_mul, eqn]

/-! ## Center, terminals, outer samples -/

variable {S O : Type*}

/-- Amplitude: `b` at center, 1 on terminals, 0 on outer samples. -/
def amp (b : ℝ) : Unit ⊕ S ⊕ O → ℝ :=
  Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))

@[simp] lemma amp_center (b : ℝ) (u : Unit) : amp (S := S) (O := O) b (.inl u) = b := rfl

@[simp] lemma amp_term (b : ℝ) (s : S) : amp (O := O) b (.inr (.inl s)) = 1 := rfl

@[simp] lemma amp_outer (b : ℝ) (s : O) : amp (S := S) b (.inr (.inr s)) = 0 := rfl

variable {b : ℝ} (hb : b ∈ Set.Ioc 0 1) (ν : Mean S) (μ : Mean O)

include hb in
lemma amp_bounds (i : Unit ⊕ S ⊕ O) : amp b i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases i with _|(_|_)
  · exact ⟨hb.1.le, hb.2⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A test in the center / terminal / outer format, with shifts affine in the amplitude.
The source gives weight `b` to the terminals. -/
def three : JensenTest (Unit ⊕ S ⊕ O) :=
  affine (.inl ())
    ((μ.map (fun s ↦ .inr (.inr s))).mix (ν.map (fun s ↦ .inr (.inl s)))
      (t := b) ⟨hb.1.le, hb.2⟩)
    (τ := amp b)
    (HasBound.of_abs_le fun s ↦ (abs_of_nonneg (amp_bounds hb s).1).trans_le (amp_bounds hb s).2)
    (by simp)

@[simp] lemma three_center : (three hb ν μ).center = .inl () := rfl

@[simp] lemma three_source (f : Unit ⊕ S ⊕ O → ℝ) :
    (three hb ν μ).source f =
      (1-b) * μ (fun s ↦ f (.inr (.inr s))) + b * ν (fun s ↦ f (.inr (.inl s))) :=
  rfl

lemma three_h : (three hb ν μ).h = shifts (amp b) := rfl

lemma scale_amp : (three hb ν μ).Scale (amp b) where
  mem := ⟨0, 1, fun s ↦ by simp⟩
  pos := hb.1
  nonneg s := (amp_bounds hb s).1
  le_one s := (amp_bounds hb s).2

end JensenTest

end OAI.NumberTheory.Langlands
