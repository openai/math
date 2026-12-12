module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Clouds of vertical evaluations

Interface for vertical estimates and arithmetic (§§V, N, B.4 of paper 1).
Collections of substitutions in the generic sheet algebra with ε,
typically evaluating in truncated period rings on a range of paths.
The trace bound feeds the arithmetic of the growing-cover construction;
we isolate a predicate (`Flavor`) to pass other requirements around
opaquely for this part of the proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Polynomial Curves
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] {L : Line ℚ}

/-- Generic sheet algebra. -/
abbrev PX.H (A : Cover L) := PX.K p ⊗[L.R] A

/-- Inclusion into the generic sheet algebra. -/
def PX.ι (A : Cover L) : A →ₐ[L.R] PX.H p A :=
  Algebra.TensorProduct.includeRight

/-- Evaluations with shifts indexed by `I`, on a collection of events.
Length-`l`: kills ε^l. -/
structure Cloud (l : ℕ) (A : Cover L) (I : Type) where
  R : Type
  [ring : NormedCommRing R]
  [ultra : IsUltrametricDist R]
  [one : NormOneClass R]
  [algebra : Algebra ℚ R]
  Event : Type 1
  ev : Event → Polynomial (PX.H p A) →+* R
  shift : Event → I → R
  nil (ω) : (ev ω X)^l = 0
  norm_eps (ω) : ‖ev ω X‖ ≤ 1
  norm_scalar (ω) (x : PX.K p) : ‖ev ω (C (algebraMap _ _ x))‖ = ‖x‖

/-- A requirement on clouds parameterized by growth level `m` and
length-dependent cost `c`. -/
abbrev Flavor (L : Line ℚ) :=
  ∀ (_m _c : ℕ) (l : ℕ) [NeZero l] (A : Cover L) (I : Type), Cloud p l A I → Prop

variable {p}

namespace Cloud

attribute [instance] ring ultra one algebra

variable {l : ℕ} {A : Cover L} {I : Type} (g : Cloud p l A I)

/-- Trace bound: the norm loss doesn't depend on sheet depth. -/
def Traces (c : ℕ) : Prop :=
  ∀ (y : Polynomial (PX.H p A)) (B : ℝ), 0 ≤ B → (∀ ω, ‖g.ev ω y‖ ≤ B) →
    ∀ j < l, ‖Algebra.trace (PX.K p) _ (y.coeff j)‖ ≤ c * B

lemma Traces.mono {g : Cloud p l A I} {c c' : ℕ} (h : g.Traces c) (h' : c ≤ c') :
    g.Traces c' :=
  fun y B hB hy j hj => (h y B hB hy j hj).trans (by gcongr)

/-- Evaluation on Gauss scalars. -/
def scalar (ω : g.Event) : PX.K p →+* g.R :=
  ((g.ev ω).comp C).comp (algebraMap _ _)

@[simp] lemma norm_scalar_apply (ω : g.Event) (x) : ‖g.scalar ω x‖ = ‖x‖ :=
  g.norm_scalar ..

lemma ev_congr (ω : g.Event) {y z} (h : ∀ j < l, y.coeff j = z.coeff j) :
    g.ev ω y = g.ev ω z := by
  have : X^l ∣ y-z := X_pow_dvd_iff.mpr <| by simpa [sub_eq_zero]
  simpa [g.nil, sub_eq_zero] using map_dvd (g.ev ω) this

lemma norm_scalar_mul (ω : g.Event) (x) (y : g.R) :
    ‖g.scalar ω x * y‖ = ‖x‖ * ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine le_antisymm ((norm_mul_le ..).trans (by simp)) ?_
  have h := norm_mul_le (g.scalar ω x⁻¹) (g.scalar ω x * y)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hx, map_one, one_mul,
    norm_scalar_apply, norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hx)).mp h

/-- Local estimates used for volume comparison. -/
structure Fair (m c : ℕ) : Prop where
  lower (y : Polynomial (PX.H p A)) {h} (hh : h < l) (B : ℝ) (hB : 0 ≤ B)
      (h' : ∀ ω, ‖g.ev ω (X^h * y)‖ ≤ B) (a : PX.H p A →ₐ[PX.K p] PX.C p) :
    ‖a (y.coeff 0)‖ ≤ c * B
  upper (x) (hx : ∀ a : PX.H p A →ₐ[PX.K p] PX.C p, ‖a x‖ ≤ 1) (ω) :
    ‖g.ev ω (C x)‖ ≤ (c : ℝ)^m
  lift (x) (hx : ∀ a : PX.H p A →ₐ[PX.K p] PX.C p, ‖a x‖ ≤ 1) :
    ∃ y, y.coeff 0 = x ∧ ∀ ω, ‖g.ev ω y‖ ≤ c
  shift (ω i) : ‖g.shift ω i‖ ≤ (c : ℝ)^m
  approx (i) : ∃ y, ∀ ω, ‖g.ev ω y - g.shift ω i‖ ≤ c

lemma Fair.mono {g : Cloud p l A I} {m c c' : ℕ} (h : g.Fair m c) (h' : c ≤ c') :
    g.Fair m c' where
  lower _ _ hh _ hB h'' a := (h.lower _ hh _ hB h'' a).trans (by gcongr)
  upper x hx ω := (h.upper x hx ω).trans (by gcongr)
  lift x hx :=
    let ⟨y, hy, hy'⟩ := h.lift x hx
    ⟨y, hy, fun ω => (hy' ω).trans (by gcongr)⟩
  shift ω i := (h.shift ω i).trans (by gcongr)
  approx i :=
    let ⟨y, hy⟩ := h.approx i
    ⟨y, fun ω => (hy ω).trans (by gcongr)⟩

end Cloud

end OAI.NumberTheory.Transcendence.Deep
