module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Group.Idempotent

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

variable {M : Type*} [CommMonoid M]

/-- An inverse pair relative to an idempotent. -/
structure InversePair (m x y : M) : Prop where
  fst : m * x = x
  snd : m * y = y
  mul_eq : x * y = m

/-- Invertibility relative to an idempotent. -/
def IsInvertible (m x : M) : Prop :=
  m * x = x ∧ ∃ y, x * y = m ∧ m * y = y

variable {m n x y z x' y' : M}

namespace InversePair

theorem symm (h : InversePair m x y) : InversePair m y x :=
  ⟨h.snd, h.fst, (mul_comm ..).trans h.mul_eq⟩

theorem idempotent (h : InversePair m x y) : IsIdempotentElem m := by
  calc
    m * m = m * (x * y) := by rw [h.mul_eq]
    _ = m := by rw [← mul_assoc, h.fst, h.mul_eq]

theorem unique (h : InversePair m x y) (h' : InversePair m x z) : y = z := by
  calc
    y = m * y := h.snd.symm
    _ = z := by rw [← h'.mul_eq, mul_right_comm, h.mul_eq, h'.snd]

theorem self (h : IsIdempotentElem m) : InversePair m m m := ⟨h, h, h⟩

theorem mul' (h : InversePair m x y) (h' : InversePair n x' y') :
    InversePair (m * n) (x * x') (y * y') where
  fst := by rw [mul_mul_mul_comm, h.fst, h'.fst]
  snd := by rw [mul_mul_mul_comm, h.snd, h'.snd]
  mul_eq := by rw [mul_mul_mul_comm, h.mul_eq, h'.mul_eq]

theorem mul (h : InversePair m x y) (h' : InversePair m x' y') :
    InversePair m (x * x') (y * y') := by
  have h'' := h.mul' h'
  rwa [h.idempotent.eq] at h''

theorem map (h : InversePair m x y) {N : Type*} [CommMonoid N] (f : M → N)
    (hf : ∀ a b, f (a * b) = f a * f b) :
    InversePair (f m) (f x) (f y) where
  fst := by rw [← hf, h.fst]
  snd := by rw [← hf, h.snd]
  mul_eq := by rw [← hf, h.mul_eq]

theorem isInvertible (h : InversePair m x y) : IsInvertible m x :=
  ⟨h.fst, _, h.mul_eq, h.snd⟩

variable [PartialOrder M] [IsOrderedMonoid M]

theorem le_of_mul_le (h : InversePair m x y) (hz : m * z = z) (e : x * z ≤ m) : z ≤ y := by
  calc
    z = (x * z) * y := by rw [mul_right_comm, h.mul_eq, hz]
    _ ≤ m * y := mul_le_mul' e le_rfl
    _ = y := h.snd

theorem antitone (h : InversePair m x y) (h' : InversePair m x' y') (e : x ≤ x') :
    y' ≤ y :=
  h.le_of_mul_le h'.snd (le_trans (mul_le_mul' e le_rfl) h'.mul_eq.le)

theorem le_iff (h : InversePair m x y) (h' : InversePair m x' y') :
    x ≤ x' ↔ y' ≤ y :=
  ⟨h.antitone h', h'.symm.antitone h.symm⟩

end InversePair

namespace IsInvertible

theorem exists_pair (h : IsInvertible m x) : ∃ y, InversePair m x y := by
  obtain ⟨hx, y, hxy, hy⟩ := h
  exact ⟨y, hx, hy, hxy⟩

theorem idempotent (h : IsInvertible m x) : IsIdempotentElem m :=
  h.exists_pair.choose_spec.idempotent

theorem self (h : IsIdempotentElem m) : IsInvertible m m :=
  (InversePair.self h).isInvertible

theorem mul (h : IsInvertible m x) (h' : IsInvertible m y) : IsInvertible m (x * y) := by
  obtain ⟨_, h⟩ := h.exists_pair
  obtain ⟨_, h'⟩ := h'.exists_pair
  exact (h.mul h').isInvertible

end IsInvertible

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
