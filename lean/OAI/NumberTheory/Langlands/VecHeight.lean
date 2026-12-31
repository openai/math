module

public import OAI.NumberTheory.Langlands.AdelicHeight

import OAI.NumberTheory.Langlands.CardModulus

/-!
# Affine heights

Affine vector and idèle height estimates. Denominator bound.
Properness of these heights and GL height.
-/

public section

/-!
## Affine vector height
-/

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {ι : Type}

section

variable {K : Type} [SeminormedAddCommGroup K]

lemma one_le_vecSize (x : ι → K) : 1 ≤ vecSize x := le_max_left ..

lemma vecSize_pos (x : ι → K) : 0 < vecSize x := zero_lt_one.trans_le (one_le_vecSize x)

lemma vecSize_le (x : ι → K) {c : ℝ} (hc : 1 ≤ c) (h : ∀ i, ‖x i‖ ≤ c) :
    vecSize x ≤ c :=
  max_le hc (Real.iSup_le h (zero_le_one.trans hc))

lemma vecSize_eq_of_le_one {x : ι → K} (h : ∀ i, ‖x i‖ ≤ 1) :
    vecSize x = 1 :=
  (vecSize_le x le_rfl h).antisymm (one_le_vecSize x)

@[simp] lemma vecSize_zero : vecSize (0 : ι → K) = 1 :=
  vecSize_eq_of_le_one fun _ => by simp

lemma vecSize_const [Nonempty ι] (x : K) :
    vecSize (fun _ : ι => x) = max 1 ‖x‖ := by rw [vecSize, ciSup_const]

variable [Finite ι]

lemma norm_le_vecSize (x : ι → K) (i : ι) : ‖x i‖ ≤ vecSize x :=
  le_max_of_le_right (le_ciSup (Set.finite_range (fun i => ‖x i‖)).bddAbove i)

omit [Finite ι] in
lemma vecSize_eq_norm [Fintype ι] (x : ι → K) :
    vecSize x = max 1 ‖x‖ :=
  (vecSize_le _ (le_max_left ..) (fun i => le_max_of_le_right (norm_le_pi_norm x i))).antisymm
    (max_le (one_le_vecSize _) ((pi_norm_le_iff_of_nonneg (vecSize_pos _).le).mpr
      (norm_le_vecSize x)))

@[fun_prop] lemma continuous_vecSize : Continuous (vecSize (ι := ι) (K := K)) := by
  cases nonempty_fintype ι
  simp_rw [show vecSize (ι := ι) (K := K) = _ from funext vecSize_eq_norm]
  fun_prop

lemma exists_eq_vecSize {x : ι → K} (h : 1 < vecSize x) :
    ∃ i, ‖x i‖ = vecSize x := by
  have hn : Nonempty ι := by
    by_contra hn
    exact h.not_ge (vecSize_le _ le_rfl fun i => (hn ⟨i⟩).elim)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ‖x i‖)
  refine ⟨i, le_antisymm (norm_le_vecSize _ _) (vecSize_le _ ?_ hi)⟩
  exact le_of_not_gt fun hl => h.not_ge (vecSize_le _ le_rfl fun j => (hi j).trans hl.le)

end

variable {F : Type} [Field F] [NumberField F]

namespace Adele

lemma one_le_vecHeight (x : ι → Adele F) : 1 ≤ vecHeight x :=
  one_le_finprod fun _ => one_le_pow₀ (one_le_vecSize _)

lemma vecHeight_pos (x : ι → Adele F) : 0 < vecHeight x :=
  zero_lt_one.trans_le (one_le_vecHeight _)

lemma vecHeight_const [Nonempty ι] (x : Adele F) :
    vecHeight (fun _ : ι => x) = affHeight x := by
  simp only [vecHeight, vecSize_const, affHeight]

lemma one_le_affHeight (x : Adele F) : 1 ≤ affHeight x := by
  rw [← vecHeight_const (ι := Unit)]; apply one_le_vecHeight

lemma affHeight_pos (x : Adele F) : 0 < affHeight x :=
  zero_lt_one.trans_le (one_le_affHeight _)

private lemma often_finite :
    ∀ᶠ v : Place F in cofinite, ∀ x ∈ v.ring, ‖x‖ ≤ 1 :=
  Place.eventually_iff_finite.mpr (Eventually.of_forall fun _ _ hx => hx)

section
variable [Finite ι]

lemma placeProd_vecHeight (x : ι → Adele F) :
    PlaceProd (fun v => vecSize (fun i => x i v)) (vecHeight x) := by
  refine ⟨fun _ => (vecSize_pos _).le, ?_, rfl⟩
  have hx : ∀ᶠ v in cofinite, ∀ i, x i v ∈ v.ring :=
    eventually_all.mpr fun i => (x i).prop
  filter_upwards [often_finite, hx] with v hv h
  exact vecSize_eq_of_le_one fun i => hv _ (h i)

@[fun_prop]
lemma continuous_vecHeight : Continuous (vecHeight (ι := ι) (F := F)) := by
  refine PlaceProd.continuous placeProd_vecHeight (fun v => ?_) (fun x => ?_)
  · exact continuous_vecSize.comp (continuous_pi fun i => (continuous_eval v).comp
      (continuous_apply i))
  · have hx : ∀ᶠ z : (ι → Adele F) × Place F in 𝓝 x ×ˢ cofinite,
        ∀ i, z.1 i z.2 ∈ z.2.ring :=
      eventually_all.mpr fun i => RestrictedProduct.eventually_prod
        Place.isOpen_ring ((continuous_apply i).tendsto x)
    filter_upwards [tendsto_snd.eventually often_finite, hx] with z hz h
    exact vecSize_eq_of_le_one fun i => hz _ (h i)

lemma vecSize_le_vecHeight (x : ι → Adele F) (v : Place F) :
    vecSize (fun i => x i v) ≤ vecHeight x :=
  (le_self_pow₀ (one_le_vecSize _) (absDegree_pos _).ne').trans
    ((placeProd_vecHeight x).le_all (fun _ => one_le_vecSize _) v)

end

lemma placeProd_affHeight (x : Adele F) :
    PlaceProd (fun v => max 1 ‖x v‖) (affHeight x) := by
  simpa only [vecHeight_const, vecSize_const] using placeProd_vecHeight (fun _ : Unit => x)

@[fun_prop]
lemma continuous_affHeight : Continuous (affHeight (F := F)) := by
  have : Continuous fun x : Adele F => vecHeight (fun _ : Unit => x) := by fun_prop
  simpa only [vecHeight_const] using this

lemma norm_le_affHeight (x : Adele F) (v : Place F) : ‖x v‖ ≤ affHeight x := by
  apply (le_max_right 1 _).trans
  simpa only [vecHeight_const, vecSize_const] using
    vecSize_le_vecHeight (fun _ : Unit => x) v

lemma affHeight_le_vecHeight [Finite ι] (x : ι → Adele F) (i : ι) :
    affHeight (x i) ≤ vecHeight x :=
  (placeProd_affHeight _).le (placeProd_vecHeight x)
    fun v => max_le (one_le_vecSize _) (norm_le_vecSize (fun j => x j v) i)

lemma affHeight_mul_le (x y : Adele F) :
    affHeight (x * y) ≤ affHeight x * affHeight y := by
  refine (placeProd_affHeight _).le ((placeProd_affHeight x).mul (placeProd_affHeight y)) ?_
  intro v
  change max 1 ‖x v * y v‖ ≤ _
  rw [norm_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
    (mul_le_mul (le_max_right ..) (le_max_right ..) (norm_nonneg _)
      (zero_le_one.trans (le_max_left ..)))

end Adele

end OAI.NumberTheory.Langlands

/-!
## Clearing denominators at finite places

One positive rational integer, bounded by vector height, clears
all finite-place denominators. Locally use the size of a quotient ring.
-/

namespace OAI.NumberTheory.Langlands.Adele

variable {ι : Type} [Finite ι]

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma cast_card_zero (R : Type) [Ring R] : (Nat.card R : R) = 0 := by
  cases finite_or_infinite R
  · cases nonempty_fintype R
    rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]

private lemma local_denom (x : ι → K) :
    ∃ m : ℕ, (m : ℝ) = vecSize x ^ absDegree K ∧ ‖(m : K)‖ * vecSize x ≤ 1 := by
  rcases (one_le_vecSize x).eq_or_lt with h|h
  · exact ⟨1, by simp [← h], by simp [← h]⟩
  obtain ⟨i, hi⟩ := exists_eq_vecSize h
  let y : integers K := ⟨(x i)⁻¹, by
    change ‖(x i)⁻¹‖ ≤ 1
    rw [norm_inv, hi]
    exact inv_le_one_of_one_le₀ h.le⟩
  have hy : ‖(y : K)‖ = (vecSize x)⁻¹ := by simp [y, hi]
  let m := Nat.card (integers K ⧸ Ideal.span {y})
  refine ⟨m, ?_, ?_⟩
  · have hn : (y : K) ≠ 0 := norm_pos_iff.mp (hy.symm ▸ inv_pos.mpr (vecSize_pos x))
    rw [integers.card_quotient_span_modulus hn, coe_modulus, hy, inv_pow, inv_inv]
  · obtain ⟨z, hz⟩ : y ∣ (m : integers K) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_natCast]; exact cast_card_zero _))
    have hz' : (m : K) = (y : K) * (z : K) :=
      (map_natCast (integers K).subtype m).symm.trans (congrArg Subtype.val hz)
    rw [hz', norm_mul, hy, mul_right_comm, inv_mul_cancel₀ (vecSize_pos _).ne', one_mul]
    exact z.prop

end

variable {F : Type} [Field F] [NumberField F]

lemma exists_vecHeight_denominator (x : ι → Adele F) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ vecHeight x ∧
      ∀ (v : Place F), IsUltrametricDist v.Comp →
        ‖(m : v.Comp)‖ * vecSize (fun i => x i v) ≤ 1 := by
  classical
  let f (v) := vecSize (fun i => x i v)
  have hp : PlaceProd f (vecHeight x) := placeProd_vecHeight x
  have hs : Set.Finite {v | f v ≠ 1} := hp.tail
  let s := hs.toFinset
  have h₀ (v) (hv : v ∉ s) : f v = 1 := by simpa [s] using hv
  have hex (v : Place F) :
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ f v ^ absDegree v.Comp ∧
        (IsUltrametricDist v.Comp → ‖(m : v.Comp)‖ * f v ≤ 1) := by
    by_cases hv : IsUltrametricDist v.Comp
    · obtain ⟨m, hm, hn⟩ := local_denom (fun i => x i v)
      refine ⟨m, ?_, hm.le, fun _ => hn⟩
      exact_mod_cast (show (0 : ℝ) < m from hm.symm ▸ pow_pos (vecSize_pos _) _)
    · exact ⟨1, Nat.zero_lt_one, by rw [Nat.cast_one]; exact one_le_pow₀ (one_le_vecSize _),
        fun h => (hv h).elim⟩
  choose m hm hle hd using hex
  refine ⟨∏ v ∈ s, m v, Finset.prod_pos (fun v _ => hm v), ?_, fun v hv => ?_⟩
  · rw [Nat.cast_prod, hp.eq_prod h₀]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => hle _)
  · change _ * f v ≤ 1
    by_cases h : v ∈ s
    · rw [← Finset.mul_prod_erase _ _ h, Nat.cast_mul, norm_mul, mul_right_comm]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hd v hv)).trans (IsUltrametricDist.norm_natCast_le_one _ _)
    · rw [h₀ v h, mul_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _

lemma exists_denominator (x : ι → Adele F) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ vecHeight x ∧
      ∀ (v : FinPlace F) i, ‖(m : v.toPlace.Comp) * x i v.toPlace‖ ≤ 1 := by
  obtain ⟨m, hm, hle, hd⟩ := exists_vecHeight_denominator x
  refine ⟨m, hm, hle, fun v i => ?_⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_le_vecSize (fun j => x j v.toPlace) i)
    (norm_nonneg _)).trans (hd _ inferInstance)

end OAI.NumberTheory.Langlands.Adele

/-!
## Properness of adelic heights
-/

namespace OAI.NumberTheory.Langlands

open Filter Topology Set

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

namespace Adele

private lemma tail (c : ℝ) :
    ∀ᶠ v : Place F in cofinite, ∀ x : Adele F, affHeight x ≤ c → x v ∈ v.ring := by
  have h : ∀ᶠ v : Place F in cofinite, ∀ m : Fin (⌊c⌋₊ + 1),
      (m.val : v.Comp)⁻¹ ∈ v.ring := by
    refine eventually_all.mpr fun m => ?_
    filter_upwards [(algebraMap F (Adele F) (m.val : F)⁻¹).prop] with v hv
    change (algebraMap F (Adele F) (m.val : F)⁻¹) v ∈ v.ring at hv
    rwa [algebraMap_apply, map_inv₀, map_natCast] at hv
  rw [Place.eventually_iff_finite] at h ⊢
  filter_upwards [h] with v hv x hx
  obtain ⟨m, hm, hle, hd⟩ := exists_denominator (fun _ : Unit => x)
  rw [vecHeight_const] at hle
  have hi : m ≤ ⌊c⌋₊ := Nat.le_floor (hle.trans hx)
  have hmi : (m : v.toPlace.Comp)⁻¹ ∈ v.toPlace.ring := hv ⟨m, Nat.lt_succ_of_le hi⟩
  have hmx : (m : v.toPlace.Comp) * x v.toPlace ∈ v.toPlace.ring := hd v ()
  have hne : (m : v.toPlace.Comp) ≠ 0 := by exact_mod_cast hm.ne'
  simpa [hne] using v.toPlace.ring.mul_mem hmi hmx

lemma isCompact_affHeight_le (c : ℝ) :
    IsCompact {x : Adele F | affHeight x ≤ c} := by
  let S := {x : Adele F | affHeight x ≤ c}
  let V (v : Place F) := closure ((eval v) '' S)
  have h : IsCompact {x : Adele F | ∀ v, x v ∈ V v} := by
    refine RestrictedProduct.isCompact_box (fun v => ?_) ?_
    · refine (isCompact_closedBall (0 : v.Comp) c).of_isClosed_subset isClosed_closure ?_
      refine closure_minimal (image_subset_iff.mpr fun x hx => ?_) Metric.isClosed_closedBall
      exact mem_preimage.mpr (mem_closedBall_zero_iff.mpr
        ((norm_le_affHeight x v).trans hx))
    · exact (tail c).mono fun v hv =>
        closure_minimal (image_subset_iff.mpr hv) v.isClosed_ring
  exact h.of_isClosed_subset (isClosed_le continuous_affHeight continuous_const)
    fun _ hx _ => subset_closure (mem_image_of_mem _ hx)

lemma isCompact_vecHeight_le {ι : Type} [Finite ι] (c : ℝ) :
    IsCompact {x : ι → Adele F | vecHeight x ≤ c} :=
  (isCompact_pi_infinite (fun _ => isCompact_affHeight_le c)).of_isClosed_subset
    (isClosed_le continuous_vecHeight continuous_const)
    fun x hx i => (affHeight_le_vecHeight x i).trans hx

end Adele

namespace MGL

lemma entry_affHeight_le (g : MGL n (Adele F)) (i j : Fin n) :
    Adele.affHeight (g.val i j) ≤ height g :=
  (Adele.placeProd_affHeight _).le (placeProd_height _) fun v =>
    max_le (one_le_groupSize _) (entry_le_groupSize (eval v g) i j)

lemma isCompact_height_le (c : ℝ) :
    IsCompact {g : MGL n (Adele F) | height g ≤ c} := by
  let S := {A : Matrix (Fin n) (Fin n) (Adele F) | ∀ i j, Adele.affHeight (A i j) ≤ c}
  have hc : IsCompact S := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => Adele.isCompact_affHeight_le c
  have h : IsCompact ((Units.embedProduct _) ⁻¹'
      (S ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' S))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hc.prod (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage hc))
  exact h.of_isClosed_subset (isClosed_le continuous_height continuous_const)
    fun g hg => ⟨fun i j => (entry_affHeight_le g i j).trans hg,
      fun i j => (entry_affHeight_le g⁻¹ i j).trans ((height_inv _).trans_le hg)⟩

end MGL
end OAI.NumberTheory.Langlands

/-!
## Idèle estimates
-/

namespace OAI.NumberTheory.Langlands.Idele

open Filter Topology

variable {F : Type} [Field F] [NumberField F]

lemma placeProd_modulus (x : Idele F) :
    PlaceProd (fun v => ‖x.val v‖) (modulus F x : ℝ) := by
  have ht : ∀ᶠ v in cofinite, ‖x.val v‖ = 1 := by
    filter_upwards [eventually_modulusUnits x] with v hv
    exact (modulusUnits_eq_one_iff _ (x v)).mp hv
  refine ⟨fun _ => norm_nonneg _, ht, ?_⟩
  have hp : HasProd (fun v => ‖x.val v‖ ^ absDegree v.Comp) (modulus F x : ℝ) := by
    simp_rw [← coe_modulus]
    exact (hasProd_modulus_val x).map NNReal.toRealHom NNReal.continuous_coe
  exact hp.tprod_eq.symm.trans (tprod_eq_finprod (ht.mono fun v hv => by simp only [hv, one_pow]))

lemma placeProd_height (x : Idele F) :
    PlaceProd (fun v => max 1 (max ‖x.val v‖ ‖x⁻¹.val v‖)) (height x) := by
  refine ⟨fun _ => zero_le_one.trans (le_max_left ..), ?_, rfl⟩
  filter_upwards [(placeProd_modulus x).tail, (placeProd_modulus x⁻¹).tail] with v hv hv'
  rw [hv, hv', max_self, max_self]

lemma one_le_height (x : Idele F) : 1 ≤ height x :=
  (placeProd_height x).one_le fun _ => le_max_left ..

lemma height_pos (x : Idele F) : 0 < height x := zero_lt_one.trans_le (one_le_height x)

@[simp] lemma height_inv (x : Idele F) : height x⁻¹ = height x :=
  (placeProd_height _).unique (placeProd_height _) fun _ => by
    rw [inv_inv, max_comm ‖_‖]

lemma height_eq (x : Idele F) :
    height x = Adele.affHeight x.val * Adele.affHeight x⁻¹.val := by
  refine (placeProd_height x).unique
    ((Adele.placeProd_affHeight _).mul (Adele.placeProd_affHeight _)) fun v => ?_
  have h : ‖x.val v‖ * ‖x⁻¹.val v‖ = 1 := by
    rw [← norm_mul]
    change ‖(x.val * x⁻¹.val) v‖ = _
    rw [Units.mul_inv]
    exact norm_one
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans (le_max_left ..)), one_mul,
    mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, h]
  rw [max_comm ‖_‖ 1, max_max_max_comm, max_self, max_comm ‖x.val v‖]

lemma affHeight_le (x : Idele F) : Adele.affHeight x.val ≤ height x := by
  rw [height_eq]
  exact le_mul_of_one_le_right (Adele.affHeight_pos _).le (Adele.one_le_affHeight _)

@[fun_prop]
lemma continuous_height : Continuous (height (F := F)) := by
  rw [funext height_eq]
  fun_prop

lemma height_mul_le (x y : Idele F) : height (x * y) ≤ height x * height y := by
  rw [height_eq, height_eq, height_eq, mul_inv, mul_mul_mul_comm]
  exact mul_le_mul (Adele.affHeight_mul_le ..) (Adele.affHeight_mul_le ..)
    (Adele.affHeight_pos _).le (mul_nonneg (Adele.affHeight_pos _).le (Adele.affHeight_pos _).le)

lemma modulus_le_height (x : Idele F) : (modulus F x : ℝ) ≤ height x :=
  (placeProd_modulus x).le (placeProd_height x) fun _ => le_max_of_le_right (le_max_left ..)

lemma isCompact_height_le (c : ℝ) : IsCompact {x : Idele F | height x ≤ c} := by
  let S := {x : Adele F | Adele.affHeight x ≤ c}
  have hc : IsCompact S := Adele.isCompact_affHeight_le c
  have h : IsCompact ((Units.embedProduct _) ⁻¹'
      (S ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' S))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hc.prod (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage hc))
  exact h.of_isClosed_subset (isClosed_le continuous_height continuous_const)
    fun x hx => ⟨(affHeight_le x).trans hx, (affHeight_le x⁻¹).trans ((height_inv _).trans_le hx)⟩

lemma vecHeight_smul_of_one {ι : Type} [Finite ι] (t : Idele F) (y : ι → Adele F) (i : ι)
    (hi : t.val * y i = 1) :
    Adele.vecHeight (t.val • y) ≤ (modulus F t : ℝ) * Adele.vecHeight y := by
  refine (Adele.placeProd_vecHeight _).le
    ((placeProd_modulus t).mul (Adele.placeProd_vecHeight y)) fun v => ?_
  have h (j) : ‖(t.val * y j) v‖ ≤ ‖t.val v‖ * vecSize (fun j => y j v) := by
    change ‖t.val v * y j v‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_vecSize (fun j => y j v) j) (norm_nonneg _)
  refine vecSize_le _ ?_ h
  have hi' := h i
  rw [hi] at hi'
  exact (norm_one (α := v.Comp)).symm.trans_le hi'

end OAI.NumberTheory.Langlands.Idele
