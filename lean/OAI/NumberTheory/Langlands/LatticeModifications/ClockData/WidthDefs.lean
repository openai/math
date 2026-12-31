module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-!
# Effective widths and nominal volume

Numerical ingredients of Paper 4 `tag:jump`, `tag:nominal` using the standard/dual
simplification: the two outer actual jumps on
each leg contribute the same negative-panel class, middle jump is scalar.
This file gives numerical definitions only; interpretation via intersection
numbers etc is separate. The two outer jumps are indexed `onset` and
mirror-image of `onset`, which accounts also for dummy padding on both
sides (see `ClockData`).

Lengths account for exponentiated leg clocks. Width is the combination
of lengths contributing to each panel, sign-normalized to be positive on
strict colors. The volume is computed on widths. In our applications with
even total dimension on legs, restoring signs for volume does not change it.
Finally, one normalizes by reference volume to get `lenRR`. Possibly
folded: lengths from folded clocks use folded references.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

section

variable {R : Type*} [Ring R]

/-- Convert lengths to panel widths. -/
def span : (c.Jump → R) →ₗ[R] c.Panel → R :=
  let π (j : c.Jump) : (c.Jump → R) →ₗ[R] R := LinearMap.proj j
  LinearMap.pi fun
    | .inl i => π (c.onset (.inl i)) +
      π ⟨.inl i, (c.onsetLeg i).rev⟩
    | .inr i => π ⟨.inr i, (1 : Fin 2)⟩ -
      π ⟨.inr i, (0 : Fin 2)⟩

/-- Restore signs of widths for panel classes. -/
def signed : (c.Panel → R) →ₗ[R] c.Panel → R :=
  LinearMap.pi fun
    | .inl i => -LinearMap.proj (.inl i)
    | .inr i => LinearMap.proj (.inr i)

@[simp] lemma span_inl (x : c.Jump → R) (i) :
    c.span x (.inl i) = x (c.onset (.inl i)) + x ⟨.inl i, (c.onsetLeg i).rev⟩ :=
  rfl

@[simp] lemma span_inr (x : c.Jump → R) (i) :
    c.span x (.inr i) = x ⟨.inr i, (1 : Fin 2)⟩ - x ⟨.inr i, (0 : Fin 2)⟩ :=
  rfl

@[simp] lemma signed_inl (x : c.Panel → R) (i) : c.signed x (.inl i) = -x (.inl i) := rfl
@[simp] lemma signed_inr (x : c.Panel → R) (i) : c.signed x (.inr i) = x (.inr i) := rfl

end

variable [Fintype Leg] {R : Type*} [Field R]

/-- (Unnormalized) volume polynomial as a function of widths. -/
def volume (w : c.Panel → R) : R := ∏ i, w i ^ c.dim i / (c.dim i).factorial

/-- Reference-normalized volume as a function of lengths. -/
def lenRR (r : Leg → ℝ) [Algebra ℝ R] (x : c.Jump → R) : R :=
  c.volume (c.span x) / algebraMap ℝ R (c.vol r)

/-- Reference-normalized volume as a function of color coordinates. -/
def nominal (r : Leg → ℝ) {C : Type*} [Fintype C] (cols : C → c.Color) (x : C → ℝ) : ℝ :=
  c.lenRR r (c.polar cols x)

/-- Boost factor: reference volume times speed product. -/
def fast (r : Leg → ℝ) (t : c.Color) : ℝ :=
  c.vol r * ∏ i, (c.speed t i) ^ c.dim i

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
