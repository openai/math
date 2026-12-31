module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Heat

/-!
# Counts in a panel test
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open Pair Party Rink
open scoped Ac

open Finset

variable {τ : Type} {dv : τ → ℕ} {p : Panel dv}
  (t : p.Test)

theorem layer_card (k) :
    Nat.card (t.Layer k) = t.size.choose k := by
  let f : t.Cube ≃ Finset (Fin t.size) :=
    { toFun := fun s => univ.filter fun i => s i
      invFun := fun u i => decide (i ∈ u)
      left_inv := by intro s; funext i; simp
      right_inv := by intro u; ext; simp }
  let e : t.Layer k ≃ ↥(powersetCard k (univ : Finset (Fin t.size))) :=
    f.subtypeEquiv (by
      intro s
      change t.wt s = k ↔ f s ∈ powersetCard k univ
      simp [Panel.Test.wt, f])
  rw [Nat.card_congr e]
  simp

theorem layer_zero : Subsingleton (t.Layer 0) :=
  Finite.card_le_one_iff_subsingleton.mp (by rw [layer_card, Nat.choose_zero_right])

theorem layer_le {k} (i : t.Layer k) : k ≤ t.size :=
  le_trans (le_of_eq (Eq.symm i.property)) (t.wt_le _)

variable {t} {W J : Type*} {D : Course W J}

/-- The course uses binomial weights for this panel size. -/
structure Bino (D : Course W J) (t : p.Test) : Prop where
  last : D.last = t.size
  weight (k) : k < D.last → D.q k = t.size.choose (k+1)

namespace Bino

theorem high (b : Bino D t) (k) (hk : k < D.last) :
    D.q k = Nat.card (t.Layer (k+1)) := by
  rw [layer_card, b.weight k hk]

theorem ends (b : Bino D t) (k) (hk : D.last < k) : IsEmpty (t.Layer k) :=
  ⟨fun i => hk.not_ge ((layer_le t i).trans b.last.ge)⟩

theorem alternating (b : Bino D t) :
    ∑ k ∈ range D.last, (-1)^k * D.q k = 1 := by
  suffices ∑ k ∈ range D.last, (-1 : ℝ)^k * (t.size.choose (k+1) : ℝ) = 1 by
    refine Eq.trans (sum_congr rfl fun k hk => ?_) this
    rw [b.weight k (mem_range.mp hk)]
  rw [b.last]
  have h := add_pow (-1 : ℝ) 1 t.size
  rw [neg_add_cancel, zero_pow (by unfold Panel.Test.size; omega), sum_range_succ'] at h
  simp [pow_succ] at h
  linarith

end Bino
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
