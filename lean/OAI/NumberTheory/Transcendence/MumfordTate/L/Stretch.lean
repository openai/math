module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import OAI.NumberTheory.Transcendence.Deep.Frob.Slope
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape
public import OAI.NumberTheory.Transcendence.Compiler.Packing
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
## Frobenius stretching specification

Paper 1, §F, change of jet length. We give it for a single slot (arbitrary
finite-dimensional state/memory tape as in the archimedean analysis). A
stack of p ^ ℓ copies acts like a longer-jet tape, with the centers and the
stations adjusted.

As in §F.9 we use a slope gauge (in fact we allow the gauge to have a
finite-order pole at the cusp). We do all ℓ iterations at once.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix Filter LaurentSeries MatrixApprox Compiler Deep
open scoped Kronecker Polynomial PowerSeries

variable {p : ℕ} [Fact p.Prime]

local notation "K" => ℂ_[p]
local notation "Lr" => K⸨X⸩

section Uniform

variable {ι : Type*}

/-- Uniform lower bound on order, uniform constants in slope bound. -/
def UniformSlope (D : K[X]) (f : ι → Lr) : Prop :=
  ∃ (n : ℤ) (c : ℕ) (M : ℝ), ∀ x,
    HasOrder (f x) n ∧ Slope.Bound D (f x) c M

variable {f g : ι → ℂ_[p]⸨X⸩} {D : ℂ_[p][X]}

theorem UniformSlope.const {a : Lr} (ha : Slope D a) :
    UniformSlope D (fun _ : ι => a) := by
  obtain ⟨c, M, h⟩ := ha
  exact ⟨_, _, _, fun _ => ⟨hasOrder_order _, h⟩⟩

theorem UniformSlope.mul (hf : UniformSlope D f) (hg : UniformSlope D g) :
    UniformSlope D (fun x => f x * g x) := by
  obtain ⟨_, _, _, hf⟩ := hf
  obtain ⟨_, _, _, hg⟩ := hg
  exact ⟨_, _, _, fun x => ⟨(hf x).1.mul (hg x).1, (hf x).2.mul (hg x).2⟩⟩

theorem UniformSlope.add (hf : UniformSlope D f) (hg : UniformSlope D g) :
    UniformSlope D (fun x => f x + g x) := by
  obtain ⟨m, c, M, hf⟩ := hf
  obtain ⟨n, d, N, hg⟩ := hg
  refine ⟨min m n, max c d, max M N, fun x => ⟨?_, ?_⟩⟩
  · exact ((hf x).1.mono (min_le_left ..)).add ((hg x).1.mono (min_le_right ..))
  · exact ((hf x).2.mono (le_max_left ..) (le_max_left ..)).add
      ((hg x).2.mono (le_max_right ..) (le_max_right ..))

theorem UniformSlope.C {a : ι → K} {M : ℝ} (ha : ∀ x, ‖a x‖ ≤ M) :
    UniformSlope D (fun x => HahnSeries.C (a x)) := by
  refine ⟨0, 0, M, fun x => ⟨hasOrder_C _, .mk (.single 0 (ha x)) ?_⟩⟩
  refine fun j => ⟨HahnSeries.C (a x), .of_degreeLE ?_, ?_⟩
  · exact (DegreeLE.single 0 (a x)).mono (by positivity)
  · rw [sub_self]
    have := (norm_nonneg _).trans (ha x)
    exact .zero (by positivity)

def uniformSlopeAlgebra (D : K[X]) (ι : Type*) : Subalgebra K (ι → Lr) where
  carrier := {f | UniformSlope D f}
  mul_mem' := UniformSlope.mul
  add_mem' := UniformSlope.add
  algebraMap_mem' := fun a => UniformSlope.const (Slope.C a)

@[simp]
theorem mem_uniformSlopeAlgebra : f ∈ uniformSlopeAlgebra D ι ↔ UniformSlope D f := Iff.rfl

theorem UniformSlope.comp {κ : Type*} (hf : UniformSlope D f) (a : κ → ι) :
    UniformSlope D (fun x => f (a x)) := by
  obtain ⟨_, _, _, hf⟩ := hf
  exact ⟨_, _, _, fun x => hf (a x)⟩

theorem UniformSlope.zero : UniformSlope D (fun _ : ι => 0) := .const .zero
theorem UniformSlope.one : UniformSlope D (fun _ : ι => 1) := .const .one

theorem UniformSlope.neg (hf : UniformSlope D f) : UniformSlope D (fun x => -f x) :=
  (uniformSlopeAlgebra D ι).neg_mem hf

theorem UniformSlope.sub (hf : UniformSlope D f) (hg : UniformSlope D g) :
    UniformSlope D (fun x => f x - g x) :=
  (uniformSlopeAlgebra D ι).sub_mem hf hg

theorem UniformSlope.sum {κ : Type*} {s : Finset κ} {f : κ → ι → Lr}
    (h : ∀ y ∈ s, UniformSlope D (f y)) :
    UniformSlope D (fun x => ∑ y ∈ s, f y x) := by
  have hh : UniformSlope D (∑ y ∈ s, f y) := (uniformSlopeAlgebra D ι).sum_mem h
  simpa only [← Finset.sum_apply] using hh

end Uniform

structure Tape.PPair (t t' : Tape K) (q ℓ : ℕ) : Prop where
  depth : t.depth = t'.depth
  size : t.size = t'.size
  old (i) (hi : i < q) (j) (hj : j < t.depth) : ‖t.center i j‖ ≤ 1
  new (i) (hi : i < q) (j) (hj : j < t.depth) : ‖t'.center i j‖ ≤ 1
  congr (i) (hi : i < q) (j) (hj : j < t.depth) :
    ‖t'.center i j ^ (p ^ ℓ) - t.center i j‖ ≤ (p : ℝ)⁻¹

section

variable {ι : Type} {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

structure IsStretchGauge (q : ℕ) (D : K[X]) (F F' : ι → Steps S M K⟦X⟧)
    (J : ι → ∀ i, GL (S i) Lr) : Prop where
  slope (i) (hi : i ≤ q) (a b) :
    UniformSlope D (fun x => (J x i).val a b)
  slope_inv (i) (hi : i ≤ q) (a b) :
    UniformSlope D (fun x => (J x i)⁻¹.val a b)
  intertwine (x i) (hi : i < q) :
    (F' x i).map (HahnSeries.ofPowerSeries ℤ _) * ((J x i).val ⊗ₖ 1) =
    ((J x (i + 1)).val ⊗ₖ 1) * (F x i).map
      (fun f => LaurentSeries.expand ⟨p, (Fact.out : p.Prime).pos⟩ (f : Lr))

def StretchGauge (q : ℕ) (D : K[X]) (F F' : ι → Steps S M K⟦X⟧) : Prop :=
  ∃ J, IsStretchGauge q D F F' J

theorem IsStretchGauge.comp {q : ℕ} {D : K[X]} {F F' : ι → Steps S M K⟦X⟧}
    {J : ι → ∀ i, GL (S i) Lr} (h : IsStretchGauge q D F F' J) {κ : Type} (a : κ → ι) :
    IsStretchGauge q D (F ∘ a) (F' ∘ a) (J ∘ a) :=
  ⟨fun i hi b c => (h.slope i hi b c).comp a,
   fun i hi b c => (h.slope_inv i hi b c).comp a,
   fun x => h.intertwine (a x)⟩

theorem StretchGauge.comp {q : ℕ} {D : K[X]} {F F' : ι → Steps S M K⟦X⟧}
    (h : StretchGauge q D F F') {κ : Type} (a : κ → ι) :
    StretchGauge q D (F ∘ a) (F' ∘ a) := by
  obtain ⟨_, hJ⟩ := h
  exact ⟨_, hJ.comp a⟩

end

/-- The change of jet length for a tape. All data except family index,
length and tape centers/length schedule can be fixed first. The rank cost
relative to stretched length is proportional to the station state-memory
dimension. The exponent gain in the error is linear in log p. -/
class StretchTheorem : Prop where
  run {p : ℕ} [Fact p.Prime] {ι : Type} {S M : ℕ → Type}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (q ℓ : ℕ) (D : ℂ_[p][X]) (F : ℕ → ι → Steps S M ℂ_[p]⟦X⟧)
    (hd : ∀ n, ‖D.coeff n‖ ≤ 1)
    (hd0 : ‖D.coeff 0‖ = 1)
    (hb : ∀ c ≤ ℓ, ∀ i < q, ∀ a b, ∃ C, ∀ x n,
      ‖PowerSeries.coeff n (F c x i a b)‖ ≤ C)
    (hg : ∀ c < ℓ, StretchGauge q D (F c) (F (c + 1)))
    (B : ℝ) (hB : ∀ i ≤ q, (Fintype.card (S i × M i) : ℝ) ≤ B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ x t t', Tape.PPair t t' q ℓ →
      ∃ L R, Near
        (16 * (t.depth + 1) * (q + 1) * (D.natDegree + 1) * δ * p ^ ℓ * m * B)
        (-(Real.log p * δ * m / 2))
        (stack (fun _ : Fin (p ^ ℓ) => t.gate m q (F 0 x)))
        (warp L R (t'.gate (p ^ ℓ * m) q (F ℓ x)))

end OAI.NumberTheory.Transcendence.MumfordTate.L
