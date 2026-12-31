module

public import OAI.NumberTheory.Langlands.UFrame.Hyper
public import OAI.Analysis.Langlands.GrowthBasic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A linear projection modulo infinitesimals

For linear inequalities up to infinitesimal errors in hyperreals, possibly
on unbounded quantities, we can work with representatives `U.snap x`. Our
choice is noncanonical, linear and monotone, not a ring homomorphism.
This permits ordinary field inequality manipulations (e.g. `linarith`).

Caution: this doesn't preserve multiplication (except under extra hypotheses).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Analysis.Langlands

private theorem auxProjection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : Submodule ℝ V) (x : V) (hx : x ∉ K) :
    ∃ p : V →ₗ[ℝ] V, p x = x ∧ (∀ y, p y = 0 ↔ y ∈ K) ∧ ∀ y, p (p y) = p y := by
  have hd : Disjoint K (ℝ ∙ x) :=
    Submodule.disjoint_span_singleton.mpr fun h => (hx h).elim
  obtain ⟨L, hxL, hLK⟩ := hd.symm.exists_isCompl
  refine ⟨L.projection K hLK, ?_, ?_, ?_⟩
  · exact Submodule.projection_apply_left hLK ⟨x, hxL (Submodule.mem_span_singleton_self x)⟩
  · intro y; rw [← LinearMap.mem_ker, Submodule.ker_projection]
  · exact fun y => Submodule.projection_apply_left hLK
      ⟨_, Submodule.projection_apply_mem hLK y⟩

variable {I : Type*} (U : UFrame I)

private theorem snapExists :
    ∃ p : U.H ℝ →ₗ[ℝ] U.H ℝ,
      p 1 = 1 ∧ (∀ y, p y = 0 ↔ Infinitesimal y) ∧ ∀ y, p (p y) = p y := by
  have hl (r : ℝ) : Limited (U.std r) := by
    obtain ⟨n, h⟩ := exists_nat_gt |r|
    refine limited_iff.mpr ⟨n, ?_⟩
    ultra with i
    exact h.le
  let K : Submodule ℝ (U.H ℝ) :=
    { carrier := {y | Infinitesimal y}
      zero_mem' := infinitesimal_zero
      add_mem' := Infinitesimal.add
      smul_mem' := fun r _ h => by
        rw [U.real_smul_eq]
        exact (hl r).mul_infinitesimal h }
  exact auxProjection K 1 not_infinitesimal_one

/-- A real-linear projection choosing representatives modulo infinitesimal errors. -/
def snap : U.H ℝ →ₗ[ℝ] U.H ℝ := U.snapExists.choose

@[simp]
theorem snap_one : U.snap 1 = 1 := U.snapExists.choose_spec.1

theorem snap_eq_zero {x} : U.snap x = 0 ↔ Infinitesimal x :=
  U.snapExists.choose_spec.2.1 x

@[simp]
theorem snap_snap (x) : U.snap (U.snap x) = U.snap x :=
  U.snapExists.choose_spec.2.2 x

theorem snap_eq_snap {x y} : U.snap x = U.snap y ↔ Infinitesimal (x - y) := by
  rw [← sub_eq_zero, ← map_sub, snap_eq_zero]

theorem infinitesimal_sub_snap (x) : Infinitesimal (x - U.snap x) :=
  U.snap_eq_snap.mp (U.snap_snap x).symm

theorem snap_mul_std (x) (r : ℝ) : U.snap (x * U.std r) = U.snap x * U.std r := by
  rw [mul_comm x, ← U.real_smul_eq, map_smul, U.real_smul_eq, mul_comm]

@[simp] theorem snap_std (r : ℝ) : U.snap (U.std r) = U.std r := by
  simpa only [snap_one, one_mul] using U.snap_mul_std 1 r

theorem snap_nonneg {x} (h : 0 ≤ x) : 0 ≤ U.snap x := by
  refine le_of_not_gt fun hn => ?_
  have he : x ≤ x - U.snap x := by
    simpa using sub_le_sub_left hn.le x
  exact hn.ne <| U.snap_eq_zero.mpr <| (U.infinitesimal_sub_snap x).mono (leO_of_le h he)

theorem snap_mono : Monotone U.snap := by
  intro x y h
  rw [← sub_nonneg, ← map_sub]
  exact U.snap_nonneg (sub_nonneg.mpr h)

theorem snap_abs (x) : U.snap |x| = |U.snap x| := by
  rw [abs_eq_max_neg, U.snap_mono.map_max, map_neg, abs_eq_max_neg]

theorem snap_le_snap {x y} :
    U.snap x ≤ U.snap y ↔ x ≤ y ∨ Infinitesimal (x - y) := by
  rw [← U.snap_eq_snap]
  exact ⟨fun h => h.lt_or_eq.imp_left (fun h' => (U.snap_mono.reflect_lt h').le),
    fun h => h.elim (fun h' => U.snap_mono h') Eq.le⟩

end OAI.NumberTheory.Langlands.UFrame
