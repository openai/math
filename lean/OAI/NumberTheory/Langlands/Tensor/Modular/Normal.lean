module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Boolean

/-!
# Normalization up to ordinary restrictions
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {X K : Type} [Field K]

/-- Restriction in both directions. -/
structure Equi (x y : Test X K) : Prop where
  fwd : Test.Restricts .trivial x y
  bwd : Test.Restricts .trivial y x

variable {x y z w : Test X K}

namespace Equi

@[refl]
theorem refl (x : Test X K) : Equi x x := ⟨.refl _, .refl _⟩

@[symm]
theorem symm (h : Equi x y) : Equi y x := ⟨h.bwd, h.fwd⟩

theorem trans (h : Equi x y) (k : Equi y z) : Equi x z :=
  ⟨h.fwd.trans k.fwd, k.bwd.trans h.bwd⟩

theorem mul (h : Equi x y) (k : Equi z w) : Equi (x*z) (y*w) :=
  ⟨h.fwd.mul k.fwd, h.bwd.mul k.bwd⟩

theorem pow (h : Equi x y) (n : ℕ) : Equi (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

end Equi

variable [Finite X]

theorem eq_zero_of_restricts (h : Test.Restricts .trivial x y) (hx : x = 0) :
    y = 0 := by
  subst x
  induction y using Test.ind with
  | @h α _ A t =>
    rw [← Test.mk_zero A] at h
    obtain ⟨g, rfl⟩ := h.gates
    exact Test.mk_eq_zero.mpr (map_zero g.lin)

theorem Equi.zero_iff (h : Equi x y) : x = 0 ↔ y = 0 :=
  ⟨eq_zero_of_restricts h.fwd, eq_zero_of_restricts h.bwd⟩

variable [Nonempty X] {α : Type} [Finite α] {A : Format X α}

private theorem full_scale (full : A.IsFull) (t : α → K) (c : K) :
    Test.Restricts .trivial (Test.mk A t) (Test.mk A (c • t)) := by
  obtain ⟨g, he⟩ := (Test.Restricts.refl (τ := .trivial) (Test.mk A t)).gates
  have h := (g.scale c).restricts full t
  rwa [Gates.scale_apply, he] at h

theorem scale_restricts (A : Format X α) (t : α → K) (c : K) :
    Test.Restricts .trivial (Test.mk A t) (Test.mk A (c • t)) := by
  have e : pad A.encode (c • t) = c • pad A.encode t := by
    funext b
    by_cases hb : b ∈ Set.range A.encode
    · obtain ⟨a,rfl⟩ := hb
      simp [pad_apply A.encodes_encode.injective]
    · simp [pad_zero _ hb]
  rw [A.encodes_encode.mk t, A.encodes_encode.mk (c • t), e]
  exact full_scale (Format.isFull_legs _) _ _

theorem restricts_zero (x : Test X K) : Test.Restricts .trivial x 0 := by
  induction x using Test.ind with
  | h A t => simpa [Test.mk_zero] using scale_restricts A t 0

theorem Equi.scale (A : Format X α) (t : α → K) {c : K} (hc : c ≠ 0) :
    Equi (Test.mk A t) (Test.mk A (c • t)) :=
  ⟨scale_restricts .., by
    simpa only [inv_smul_smul₀ hc] using scale_restricts A (c • t) c⁻¹⟩

variable [NumberField K]

theorem Equi.modular (h : Equi x y) (k : Equi z w) : Modular x z ↔ Modular y w :=
  ⟨fun r => Modular.trans (of_restricts h.fwd) (r.trans (of_restricts k.bwd)),
    fun r => Modular.trans (of_restricts h.bwd) (r.trans (of_restricts k.fwd))⟩

theorem zero (x : Test X K) : Modular 0 x := of_restricts (restricts_zero x)

theorem integral_test (x : Test X K) :
    ∃ (α : Type) (_ : Finite α) (A : Format X α), A.IsFull ∧
      ∃ t, Equi x (Test.mk A t) ∧ ∀ i, IsIntegral ℤ (t i) := by
  obtain ⟨β, _, B, full, t, rfl⟩ := x.exists_full
  obtain ⟨d, hd, _, hint⟩ := clear t
  exact ⟨β, inferInstance, B, full, d • t, .scale B t hd, hint⟩

end OAI.NumberTheory.Langlands.Tensor.Modular
