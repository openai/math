module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Probe
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Plates.Hessian
import Mathlib.Tactic.LinearCombination

/-!
# Probe targets, Gram convergence and radius budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {d : ℕ}

/-- Specify target vectors by a pair of lists and a probe. -/
def stamp (z : Bool → Fin d → H) (u : H) : Stamp d → H
  | none => u
  | some (s,r) => z s r

omit [InnerProductSpace ℂ H] in
theorem Enough.bound {z : Bool → Fin d → H} {u : H} {B : ℕ}
    (h : Enough B z u) :
    8 * ∑ i, ‖stamp z u i‖ ^ 2 < 16 * (B : ℝ)^2 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [stamp]
  unfold Enough at h
  linear_combination 8 * h

/-- Linear extension from mark coordinates. -/
def assign (x : Stamp d → H) : (Stamp d → ℂ) →ₗ[ℂ] H :=
  ∑ i, (LinearMap.proj i).smulRight (x i)

theorem assign_row (x : Stamp d → H) (i) : assign x (Plates.rowC i) = x i := by
  simp [-Fintype.sum_option, assign, LinearMap.sum_apply, Plates.rowC_eq_single, Pi.single_apply]

variable (Q : QuatStr H)

/-- Convergence to target pairings. -/
structure Accurate (p : ℕ → Plates d) (x : Stamp d → H) : Prop where
  gram (a b) :
    Tendsto (fun i => (p i).gram a b) atTop (𝓝 ⟪assign x b, assign x a⟫_ℂ)
  omega (a b) :
    Tendsto (fun i => (p i).omega a b) atTop (𝓝 (Q.omega (assign x a) (assign x b)))

variable {Q} {p q : ℕ → Plates d}

theorem Accurate.tendsto_contraction {x y : Stamp d → H}
    (hp : Accurate Q p x) (hq : Accurate Q q y) (a b : Stamp d) :
    Tendsto (fun i => (p i).contraction (q i) (Plates.rowC a) (Plates.rowC a)
      (Plates.rowC b) (Plates.rowC b)) atTop (𝓝 (cross Q (x b) (y b) (x a) (y a))) := by
  unfold Plates.contraction cross
  have e :
      (⟪x a, x b⟫_ℂ * conj ⟪y a, y b⟫_ℂ).re =
        (⟪x b, x a⟫_ℂ * conj ⟪y b, y a⟫_ℂ).re := by
    nth_rw 1 [← Complex.conj_re, map_mul, inner_conj_symm]
    rw [inner_conj_symm]
  rw [Complex.add_re, e, ← Complex.add_re, ← assign_row x a, ← assign_row x b,
    ← assign_row y a, ← assign_row y b]
  exact Complex.continuous_re.continuousAt.tendsto.comp (((hp.gram ..).mul (hq.gram ..).star).add
    ((hp.omega ..).mul (hq.omega ..).star))

private lemma Accurate.diag {x : Stamp d → H} (hp : Accurate Q p x) (i : Stamp d) :
    Tendsto (fun n => (p n).gram (Plates.rowC i) (Plates.rowC i)) atTop
      (𝓝 ((‖x i‖ ^ 2 : ℝ) : ℂ)) := by
  rw [← assign_row x i, Complex.ofReal_pow]
  simpa only [inner_self_eq_norm_sq_to_K] using! hp.gram (Plates.rowC i) (Plates.rowC i)

theorem Accurate.read {x y : Stamp d → H} (hp : Accurate Q p x) (hq : Accurate Q q y)
    (c : Dial) (s : Bool) (r : Fin d) :
    Tendsto (fun n => (p n).beta (q n) c s r) atTop
      (𝓝 (reading c Q (x none) (y none) (x (some (s,r))) (y (some (s,r))))) := by
  refine ((hp.tendsto_contraction hq _ _).const_mul _).add (Tendsto.const_mul _ ?_)
  have t := ((hp.diag (some (s,r))).mul (hq.diag none)).sub
    ((hp.diag none).mul (hq.diag (some (s,r))))
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at t
  exact Complex.continuous_re.continuousAt.tendsto.comp t

theorem Accurate.tendsto_signed
    {x y : Bool → Fin d → H} {u v : H}
    (hp : Accurate Q p (stamp x u)) (hq : Accurate Q q (stamp y v)) (c : Dial) :
    Tendsto (fun i => signed ((p i).beta (q i) c)) atTop
      (𝓝 (cash fun s r => reading c Q u v (x s r) (y s r))) :=
  (tendsto_finsetSum _ fun r _ => hp.read hq c false r).sub
    (tendsto_finsetSum _ fun r _ => hp.read hq c true r)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
