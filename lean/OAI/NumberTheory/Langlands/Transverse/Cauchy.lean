module

public import OAI.NumberTheory.Langlands.Transverse.Spark
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy matrices have all square minors nonzero

For the finite projection estimate, P1 calculus:transverse. Proved by pivoting instead
of polynomial degree.
-/

namespace OAI.NumberTheory.Langlands.Transverse

private theorem pivot (a b x y u : ℚ)
    (hxy : x + y ≠ 0) (hxb : x + b ≠ 0) (hxa : x - a ≠ 0) :
    let f := u * (x + b) / (x - a)
    f * (x + y)⁻¹ * (a + y) =
      f * (x + b)⁻¹ * (a + b) + u * (x + y)⁻¹ * (y - b) := by
  dsimp
  field_simp
  ring

variable {κ ι : Type*} {x : κ → ℚ} {y : ι → ℚ}

private theorem interpolate
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, x i + y j ≠ 0)
    (r : Finset κ) (s : Finset ι) (hrs : s.card ≤ r.card) (g : ι → ℚ) :
    ∃ f : κ → ℚ, ∀ j ∈ s, ∑ i ∈ r, f i * (x i + y j)⁻¹ = g j := by
  classical
  induction r using Finset.induction_on generalizing s g with
  | empty =>
      simp only [Finset.card_empty, nonpos_iff_eq_zero, Finset.card_eq_zero] at hrs
      exact ⟨0, by simp [hrs]⟩
  | @insert a r ha ih =>
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert b s hb _ =>
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb] at hrs
        let w j := g j * (x a + y j)
        obtain ⟨u, hu⟩ := ih s (Nat.le_of_succ_le_succ hrs)
          (fun j => (w j - w b) / (y j - y b))
        let f i := u i * (x i + y b) / (x i - x a)
        let d := ∑ i ∈ r, f i * (x i + y b)⁻¹ * (x a + y b)
        refine ⟨fun i => if i = a then w b - d else f i, fun j hj => ?_⟩
        dsimp only
        apply mul_right_cancel₀ (h a j)
        rw [Finset.sum_insert ha, add_mul, ite_eq_left rfl,
          inv_mul_cancel_right₀ (h a j), Finset.sum_mul]
        have aux : (∑ i ∈ r, u i * (x i + y j)⁻¹) * (y j - y b) = w j - w b := by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simp
          have hne : y j - y b ≠ 0 :=
            sub_ne_zero.mpr (fun e => hb (hy e ▸ hj))
          rw [hu j hj, div_mul_cancel₀ _ hne]
        rw [Finset.sum_congr rfl (g := fun i =>
          f i * (x i + y b)⁻¹ * (x a + y b) + u i * (x i + y j)⁻¹ * (y j - y b)) ?_,
          Finset.sum_add_distrib, ← Finset.sum_mul (a := y j - y b), aux]
        · change w b - d + (d + (w j - w b)) = w j
          ring
        · intro i hi
          have hia : i ≠ a := fun e => ha (e ▸ hi)
          rw [ite_eq_right hia]
          exact pivot _ _ _ _ _ (h i j) (h i b) (sub_ne_zero.mpr (hx.ne hia))

public theorem mds_recip
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, x i + y j ≠ 0) :
    MDS (fun i j => (x i + y j)⁻¹) := by
  intro _ s hs g
  exact interpolate hx hy h Finset.univ s (by rwa [Finset.card_univ]) g

public theorem mds_cauchy {n : ℕ} {e : κ → Fin n} (he : Function.Injective e) :
    MDS (fun i => cauchy (e i)) := by
  have h : Function.Injective (fun j : Fin n => (j.val + 1 : ℚ)) := by
    intro j k hjk
    have := add_right_cancel hjk
    exact Fin.ext (by exact_mod_cast this)
  refine mds_recip (h.comp he) h (fun i j => ?_)
  positivity

end OAI.NumberTheory.Langlands.Transverse
