module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test

/-!
Integer probes suffice to check a price of the slot form.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

open Entangle

variable {ι : Type} [Fintype ι] (b : Fin 2)

lemma ext_probe_int (f g : Test ι →ₗ[ℝ] ℝ)
    (h : ∀ v : ι → ℤ, f (probe b (fun i => v i)) = g (probe b (fun i => v i))) (x) :
    f (probe b x) = g (probe b x) := by
  classical
  let e (i : ι) (j) : ℝ := if j = i then 1 else 0
  let z (i : ι) (j) : ℤ := if j = i then 1 else 0
  have cross (i j) : f (mix b (e i) (e j)) = g (mix b (e i) (e j)) := by
    have e_eq (i) : e i = fun k => (z i k : ℝ) := by funext k; simp [e,z]
    have sum_eq : e i + e j = fun k => ((z i + z j) k : ℝ) := by funext k; simp [e_eq]
    rw [mix_polar, sum_eq, e_eq i, e_eq j]
    rw [map_smul, map_sub, map_sub, h, h, h]
    rw [map_smul, map_sub, map_sub]
  have hx : x = ∑ i, x i • e i := by funext i; simp [e]
  rw [hx, ← mix_self]
  simp only [mix_sum1, mix_sum2, mix_smul1, mix_smul2, map_sum, map_smul, cross]

set_option backward.isDefEq.respectTransparency.types false in
lemma price_of_int {J : Type} [Fintype J] (f : Test ι →ₗ[ℝ] ℝ)
    (r : J → ℝ) (a c : J → ι)
    (h : ∀ v : ι → ℤ, f (probe b (fun i => v i)) =
      ∑ j, r j * ((v (a j) : ℝ) + (v (c j) : ℝ))^2) (x : ι → ℝ) :
    f (probe b x) = ∑ j, r j * (x (a j) + x (c j))^2 := by
  let e (i j : ι) : Test ι →ₗ[ℝ] ℝ :=
    { toFun := fun y => y b i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g := ∑ j, r j • (e (a j) (a j) + e (c j) (c j) + (2 : ℝ) • e (a j) (c j))
  have hg (v : ι → ℝ) :
      g (probe b v) = ∑ j, r j * (v (a j) + v (c j))^2 := by
    unfold g
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [e, probe, Matrix.vecMulVec_apply]
    ring
  exact (ext_probe_int b f g (fun v => (h v).trans (hg (fun i => v i)).symm) x).trans (hg x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press
