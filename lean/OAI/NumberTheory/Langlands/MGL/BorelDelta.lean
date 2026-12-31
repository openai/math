module

public import OAI.NumberTheory.Langlands.Blocks.Volume

/-!
# Borel modulus on diagonal elements

Diagonal-coordinate form of `Blocks.delta` on singleton blocks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [UnitVol R]

/-- Borel modulus in diagonal coordinates. -/
def borelDelta : (Fin n → Rˣ) →* ℝ where
  toFun a := ∏ i, ∏ j with i < j, uvol (a i) / uvol (a j)
  map_one' := by simp
  map_mul' x y := by
    simp only [Pi.mul_apply, map_mul, mul_div_mul_comm, Finset.prod_mul_distrib]

variable (a : Fin n → Rˣ)

lemma borelDelta_apply :
    borelDelta a = ∏ i, ∏ j with i < j, uvol (a i) / uvol (a j) := rfl

lemma borelDelta_pos : 0 < borelDelta a := by
  rw [borelDelta_apply]
  exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => div_pos (uvol_pos _) (uvol_pos _)

@[fun_prop]
lemma continuous_borelDelta : Continuous (borelDelta (n := n) (R := R)) := by
  change Continuous (fun a => borelDelta a)
  simp_rw [borelDelta_apply]
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact (continuous_uvol.comp (continuous_apply i)).div
    (continuous_uvol.comp (continuous_apply j)) (fun _ => (uvol_pos _).ne')

lemma borelDelta_det (d : Fin n → MGL 1 R) :
    borelDelta (fun i => det (d i)) = (Blocks.ones n).delta d := by
  simp only [borelDelta_apply, Blocks.delta_apply, Blocks.size_ones, pow_one]
  rfl

lemma borelDelta_rev : borelDelta (fun i => a i.rev) = (borelDelta a)⁻¹ := by
  simp only [borelDelta_apply, Finset.prod_filter, ← Finset.prod_inv_distrib]
  rw [Finset.prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i =>
    Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  by_cases h : j < i <;> simp [h]

lemma borelDelta_succ (b : Fin (n+1) → Rˣ) :
    borelDelta b = borelDelta (fun i : Fin n => b i.castSucc) *
      ∏ i : Fin n, uvol (b i.castSucc) / uvol (b (Fin.last n)) := by
  simp only [borelDelta_apply, Finset.prod_filter, Fin.prod_univ_castSucc]
  simp [Finset.prod_mul_distrib, (Fin.le_last _).not_gt]

lemma borelDelta_snoc (x : Rˣ) :
    borelDelta (Fin.snoc a x) = borelDelta a * (∏ i, uvol (a i)) / uvol x ^ n := by
  simp [borelDelta_succ, Finset.prod_div_distrib, mul_div_assoc]

end OAI.NumberTheory.Langlands.MGL
