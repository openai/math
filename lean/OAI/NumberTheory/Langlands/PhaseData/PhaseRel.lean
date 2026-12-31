module

public import OAI.NumberTheory.Langlands.BandPhase

/-!
# Row equivalence
-/

public section

namespace OAI.NumberTheory.Langlands.PhaseData

variable {G : Type*} {P : PhaseData G} {r s t : P.Row}

@[refl]
theorem Rel.refl (r : P.Row) : P.Rel r r := ⟨0, by simp⟩

@[symm]
theorem Rel.symm (h : P.Rel r s) : P.Rel s r := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨-i, by simp⟩

@[trans]
theorem Rel.trans (h : P.Rel r s) (h' : P.Rel s t) : P.Rel r t := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := h'
  exact ⟨j + i, by rw [zpow_add, Equiv.Perm.mul_apply]⟩

theorem Rel.step (r : P.Row) (i : ℤ) : P.Rel r ((P.step ^ i) r) := ⟨i, rfl⟩

theorem rel_equivalence (P : PhaseData G) : Equivalence P.Rel :=
  ⟨.refl, .symm, .trans⟩

theorem Valid.card [Finite G] (hP : P.Valid) :
    Nat.card G = Nat.card P.Row * P.e := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite P.Row
  have h (r : P.Row) : Fintype.card {g // P.row g = r} = P.e := by
    rw [← Nat.card_eq_fintype_card]
    exact hP.card_fiber r
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv P.row)]
  simp [Fintype.card_sigma, h, Nat.card_eq_fintype_card]

/-- Ultrametric property of the off-diagonal contacts. -/
@[expose]
def Ultrametric (P : PhaseData G) : Prop :=
  ∀ {g h k}, g ≠ k → min (P.contact g h) (P.contact h k) ≤ P.contact g k

/-- Row transitivity with contact symmetry. -/
@[expose]
def Homogeneous (P : PhaseData G) : Prop :=
  ∀ r s : P.Row, ∃ e : Equiv.Perm G, (∀ g, P.row g = r ↔ P.row (e g) = s) ∧
    ∀ g h, P.contact (e g) (e h) = P.contact g h

end OAI.NumberTheory.Langlands.PhaseData
