module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Order.Quotient
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Ordered quotient by a convex ideal

Cf. Mathlib's finite residue field order.
-/

@[expose] public section
noncomputable section

namespace OAI.RingTheory.Langlands

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Convexity property of an ideal. -/
def ConvexIdeal (I : Ideal R) : Prop :=
  ∀ ⦃x y : R⦄, 0 ≤ x → x ≤ y → y ∈ I → x ∈ I

namespace ConvexIdeal

variable [IsOrderedRing R] {I : Ideal R} (h : ConvexIdeal I)
include h

theorem connected :
    ∀ x, Set.OrdConnected (Quotient.mk (Submodule.quotientRel I) ⁻¹' {x}) := by
  refine fun _ => ⟨?_⟩
  rintro x rfl y hy z ⟨hx, hy'⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq, Submodule.quotientRel_def] at hy ⊢
  exact h (sub_nonneg.mpr hx) (sub_le_sub_right hy' x) hy

/-- Quotient order. -/
abbrev order : LinearOrder (R ⧸ I) :=
  letI := h.connected
  letI := Classical.decRel (Submodule.quotientRel I).r
  inferInstanceAs (LinearOrder (Quotient _))

theorem monotone_mk : letI := h.order; Monotone (Ideal.Quotient.mk I) := by
  let := h.connected
  exact Quotient.mk_monotone

theorem orderedRing : letI := h.order; IsOrderedRing (R ⧸ I) := by
  let := h.order
  let p := Ideal.Quotient.mk I
  have hp : Monotone p := h.monotone_mk
  have hs : Function.Surjective p := Ideal.Quotient.mk_surjective
  have z (a) (ha : 0 ≤ a) : 0 ≤ p a := map_zero p ▸ hp ha
  have : ZeroLEOneClass (R ⧸ I) := ⟨map_one p ▸ z _ zero_le_one⟩
  have : IsOrderedAddMonoid (R ⧸ I) := {
    add_le_add_left := by
      intro x y hxy z
      obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs y
      obtain ⟨c, rfl⟩ := hs z
      rcases hxy.eq_or_lt with he | he
      · rw [he]
      · rw [← map_add, ← map_add]
        exact hp (add_le_add_left (hp.reflect_lt he).le c) }
  have lift (x : R ⧸ I) (hx : 0 ≤ x) : ∃ a, 0 ≤ a ∧ p a = x := by
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨max 0 a, le_max_left .., by rw [hp.map_max, map_zero, max_eq_right hx]⟩
  apply IsOrderedRing.of_mul_nonneg
  intro x y hx hy
  obtain ⟨a, ha, rfl⟩ := lift x hx
  obtain ⟨b, hb, rfl⟩ := lift y hy
  rw [← map_mul]
  exact z _ (mul_nonneg ha hb)

end ConvexIdeal

end OAI.RingTheory.Langlands
