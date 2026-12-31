module

public import OAI.NumberTheory.Langlands.AdelicHeight

import OAI.NumberTheory.Langlands.VecHeight
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.MGL.LastRow
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-!
# Multiplicative row norm

Used on adelic row vectors nonzero everywhere, primitive at almost every place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open Matrix Filter

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def rowEval (v : Place F) (x : Fin n → Adele F) : Fin n → v.Comp :=
  fun i => x i v

structure RegularRow (x : Fin n → Adele F) : Prop where
  ne (v : Place F) : rowEval v x ≠ 0
  tail : ∀ᶠ v in cofinite, rowSize (rowEval v x) = 1

def rowVolume (x : Fin n → Adele F) : ℝ :=
  ∏ᶠ v, rowSize (rowEval v x) ^ absDegree v.Comp

lemma rowEval_vecMul (x : Fin n → Adele F) (g : MGL n (Adele F)) (v : Place F) :
    rowEval v (x ᵥ* g.val) = rowEval v x ᵥ* (eval v g).val := by
  funext i
  change Adele.eval v (∑ j, x j * g.val j i) = _
  rw [map_sum]; simp only [map_mul]
  rfl

namespace RegularRow

variable {x : Fin n → Adele F}

lemma placeProd (hx : RegularRow x) :
    PlaceProd (fun v => rowSize (rowEval v x)) (rowVolume x) :=
  ⟨fun _ => rowSize_nonneg _, hx.tail, rfl⟩

lemma pos (hx : RegularRow x) : 0 < rowVolume x :=
  hx.placeProd.pos fun v => rowSize_pos (hx.ne v)

lemma vecMul (hx : RegularRow x) (g : MGL n (Adele F)) : RegularRow (x ᵥ* g.val) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [rowEval_vecMul]
    exact vecMul_ne_zero _ (hx.ne v)
  · filter_upwards [hx.tail, eventually_maxK g] with v hv hg
    rw [rowEval_vecMul, mem_maxK.mp hg, hv]

lemma mul_le (hx : RegularRow x) (g : MGL n (Adele F)) :
    rowVolume (x ᵥ* g.val) ≤ rowVolume x * height g := by
  refine (hx.vecMul g).placeProd.le (hx.placeProd.mul (placeProd_height g)) fun v => ?_
  rw [rowEval_vecMul]
  exact (rowSize_vecMul_le ..).trans (mul_le_mul_of_nonneg_left
    (opSize_le_groupSize _) (rowSize_nonneg _))

lemma continuous (hx : RegularRow x) :
    _root_.Continuous (fun g : MGL n (Adele F) => rowVolume (x ᵥ* g.val)) := by
  refine PlaceProd.continuous (fun g => (hx.vecMul g).placeProd) ?_ ?_
  · intro v
    simp only [rowEval_vecMul]
    have : Continuous (fun g : MGL n v.Comp => rowSize (rowEval v x ᵥ* g.val)) := by fun_prop
    exact this.comp (continuous_eval v)
  · intro g
    filter_upwards [eventually_maxK_prod (g := g) tendsto_id, tendsto_snd.eventually hx.tail]
      with z hg hz
    simp only [id_eq] at hg
    rw [rowEval_vecMul, mem_maxK.mp hg, hz]

lemma smul (hx : RegularRow x) (t : Idele F) : RegularRow (t.val • x) := by
  refine ⟨fun v => ?_, ?_⟩
  · exact smul_ne_zero (t v).ne_zero (hx.ne v)
  · filter_upwards [(Idele.placeProd_modulus t).tail, hx.tail] with v ht hv
    change rowSize (t.val v • rowEval v x) = 1
    rw [rowSize_smul, ht, hv, one_mul]

lemma rowVolume_smul (hx : RegularRow x) (t : Idele F) :
    rowVolume (t.val • x) = (Idele.modulus F t : ℝ) * rowVolume x :=
  (hx.smul t).placeProd.unique ((Idele.placeProd_modulus t).mul hx.placeProd)
    fun v => rowSize_smul (t.val v) (rowEval v x)

end RegularRow

lemma regularRow_rat {x : Fin n → F} (hx : x ≠ 0) :
    RegularRow (fun i => algebraMap F (Adele F) (x i)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨fun v h => hi ((algebraMap F v.Comp).injective ?_), ?_⟩
  · rw [Pi.zero_apply, map_zero]
    exact congrFun h i
  · have h₁ : ∀ᶠ v : Place F in cofinite, ∀ j, algebraMap F v.Comp (x j) ∈ v.ring :=
      eventually_all.mpr fun j => Place.eventually_algebraMap_mem_ring (x j)
    have h₂ := Place.eventually_abv_eq_one (show x i ≠ 0 from hi)
    rw [Place.eventually_iff_finite] at *
    filter_upwards [h₁, h₂] with v h₁ h₂
    rw [rowSize_eq_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => h₁ j)
      (le_trans ?_ (norm_le_pi_norm _ i))
    exact ((v.toPlace.norm_algebraMap _).trans h₂).ge

lemma one_le_rowVolume_rat {x : Fin n → F} (hx : x ≠ 0) :
    1 ≤ rowVolume (fun i => algebraMap F (Adele F) (x i)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have p : PlaceProd (fun v : Place F => ‖algebraMap F v.Comp (x i)‖) 1 := by
    refine ⟨fun _ => norm_nonneg _, ?_, ?_⟩
    · simp only [Place.norm_algebraMap]
      exact Place.eventually_abv_eq_one hi
    · simpa only [coe_modulus] using (Place.product_formula_real hi).symm
  exact p.le (regularRow_rat hx).placeProd fun v =>
    norm_le_rowSize (fun j => algebraMap F v.Comp (x j)) i

lemma regularRow_matrix (g : MGL n (Adele F)) (i : Fin n) :
    RegularRow (g.val i) := by
  have h : RegularRow (Pi.single i (1 : Adele F)) := by
    have e : (Pi.single i 1 : Fin n → Adele F) =
        (fun j => algebraMap F _ ((Pi.single i 1 : Fin n → F) j)) := by
      funext j
      simp [Pi.single_apply]
    rw [e]
    exact regularRow_rat (by simp)
  have hr := h.vecMul g
  rw [single_vecMul, one_smul] at hr
  exact hr

lemma detNorm_le_prod_rowVolume (g : MGL n (Adele F)) :
    detNorm g ≤ ∏ i, rowVolume (g.val i) :=
  (placeProd_detNorm g).le (PlaceProd.prod _ fun i => (regularRow_matrix g i).placeProd)
    fun v => norm_det_le_prod_rowSize (eval v g).val

end OAI.NumberTheory.Langlands.MGL
