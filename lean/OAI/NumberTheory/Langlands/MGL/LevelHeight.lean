module

public import OAI.NumberTheory.Langlands.AdelicHeight
public import OAI.NumberTheory.Langlands.MGL.Level
import OAI.NumberTheory.Langlands.VecHeight
import OAI.NumberTheory.Langlands.MGL.Congruence
import OAI.NumberTheory.Langlands.CardModulus
import OAI.NumberTheory.Langlands.Place.ProductFormula
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Quantitative level estimates

Conjugation shifts principal levels at most by the square of the
finite denominator. And the index of principal level grows polynomially.
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

open Matrix

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

lemma exists_height_denominator (g : MGL n (Adele F)) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ height g ∧
      ∀ v : FinPlace F, ‖(d : v.Comp)‖ * groupSize (eval v.toPlace g) ≤ 1 := by
  let x : (Fin n × Fin n) ⊕ (Fin n × Fin n) → Adele F
    | .inl p => g.val p.1 p.2
    | .inr p => g⁻¹.val p.1 p.2
  obtain ⟨d, hd, hle, h⟩ := Adele.exists_vecHeight_denominator x
  refine ⟨d, hd, hle.trans ?_, fun v =>
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (h v.toPlace inferInstance)⟩
  · refine (Adele.placeProd_vecHeight x).le (placeProd_height g)
      fun v => vecSize_le _ (one_le_groupSize _) ?_
    rintro (p|p)
    · exact entry_le_groupSize (eval v g) _ _
    · refine (entry_le_groupSize (eval v g⁻¹) _ _).trans ?_
      rw [map_inv, groupSize_inv]
  · let y := fun i => x i v.toPlace
    refine groupSize_le _ (one_le_vecSize _) ?_ ?_
    · exact opSize_le_ultra _ (vecSize_pos _).le (fun i j => norm_le_vecSize y (.inl (i,j)))
    · rw [← map_inv]
      exact opSize_le_ultra _ (vecSize_pos _).le (fun i j => norm_le_vecSize y (.inr (i,j)))

lemma levelAt_conj (v : FinPlace F) (g : MGL n v.Comp) (d : ℕ)
    (hd : ‖(d : v.Comp)‖ * groupSize g ≤ 1)
    {m : ℕ} {x : MGL n v.Comp} (hx : x ∈ levelAt n (m*d^2) v.toPlace) :
    g⁻¹ * x * g ∈ levelAt n m v.toPlace := by
  obtain ⟨hx, hx'⟩ := (mem_levelAt v).mp hx
  have hb : opSize ((g⁻¹ * x * g).val - 1) ≤ ‖(m : v.Comp)‖ := by
    have h₁ := opSize_le_ultra _ (norm_nonneg _) hx'
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow] at h₁
    have e : (g⁻¹ * x * g).val - 1 = g⁻¹.val * (x.val - 1) * g.val := by
      rw [mul_sub, mul_one, sub_mul, Units.inv_mul]; rfl
    rw [e]
    calc
      _ ≤ opSize g⁻¹.val * opSize (x.val - 1) * opSize g.val :=
        (opSize_mul_le ..).trans (mul_le_mul_of_nonneg_right (opSize_mul_le ..)
          (opSize_nonneg _))
      _ ≤ groupSize g * (‖(m : v.Comp)‖ * ‖(d : v.Comp)‖^2) * groupSize g := by
        refine mul_le_mul (mul_le_mul ?_ h₁ (opSize_nonneg _) (groupSize_pos _).le)
          (opSize_le_groupSize _) (opSize_nonneg _)
          (mul_nonneg (groupSize_pos _).le (mul_nonneg (norm_nonneg _) (sq_nonneg _)))
        exact (opSize_le_groupSize _).trans (groupSize_inv _).le
      _ = ‖(m : v.Comp)‖ * (‖(d : v.Comp)‖ * groupSize g)^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (mul_nonneg (norm_nonneg _) (groupSize_pos _).le) hd)
  refine (mem_levelAt v).mpr ⟨mem_maxK_iff_det.mpr ⟨?_, ?_⟩,
    fun i j => (entry_le_opSize ..).trans hb⟩
  · intro i j
    rw [← sub_add_cancel (g⁻¹ * x * g).val 1, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      ((entry_le_opSize ..).trans (hb.trans (IsUltrametricDist.norm_natCast_le_one ..))) ?_)
    rw [Matrix.one_apply]; split <;> simp
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm,
      ← det_mul, Units.inv_mul, det_one, one_mul, norm_det_of_mem_maxK hx]

lemma exists_level_shift (g : MGL n (Adele F)) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ height g ^ 2 ∧
      ∀ (m : ℕ), ∀ x ∈ levelK n F (m * r), g⁻¹ * x * g ∈ levelK n F m := by
  obtain ⟨d, hd, hle, h⟩ := exists_height_denominator g
  refine ⟨d^2, pow_pos hd _, ?_, fun m x hx => mem_levelK.mpr fun v => ?_⟩
  · rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
  · rw [map_mul, map_mul, map_inv]
    have hxv := mem_levelK.mp hx v
    cases v with
    | finite v => exact levelAt_conj v _ d (h v) hxv
    | infinite v =>
      rw [levelAt_infinite, Subgroup.mem_bot] at hxv ⊢
      rw [hxv, mul_one, inv_mul_cancel]

end OAI.NumberTheory.Langlands.MGL

/-!
## Level index bound
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {m n : ℕ}

lemma prod_resCard_levelOrd (hm : m ≠ 0) (s : Finset (FinPlace F))
    (hs : ∀ v ∉ s, levelOrd v m = 0) :
    ∏ v ∈ s, resCard v.Comp ^ levelOrd v m = m ^ Module.finrank ℚ F := by
  let f (v : Place F) := (modulus v.Comp (algebraMap F _ (m : F)) : ℝ)
  have hne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hf : Function.HasFiniteMulSupport f :=
    Filter.eventually_cofinite.mp ((Place.eventually_modulus_eq_one hne).mono
      fun _ h => by unfold f; rw [h, NNReal.coe_one])
  have hi (v : InfinitePlace F) :
      f v.toPlace = (m : ℝ) ^ v.mult := by
    unfold f
    rw [coe_modulus, Place.norm_algebraMap, Place.abv_infinite, v.map_natCast, v.absDegree_comp]
  have hv (v : FinPlace F) :
      f v.toPlace = ((resCard v.Comp : ℝ) ^ levelOrd v m)⁻¹ := by
    unfold f
    rw [map_natCast, coe_modulus_eq_zpow (Nat.cast_ne_zero.mpr hm),
      ← levelOrd_cast v hm, zpow_neg, zpow_natCast]
  have e : ∏ᶠ v, f v = 1 := Place.product_formula_real hne
  rw [Place.finprod_split _ hf, finprod_eq_prod_of_mulSupport_subset _ (s := s)] at e
  · simp only [hi, hv, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_inv_distrib] at e
    rw [← div_eq_mul_inv] at e
    have e' := (eq_of_div_eq_one e).symm
    exact_mod_cast e'
  · exact fun v h => by_contra fun hn => h ((hv v).trans (by simp [hs v hn]))

private abbrev QuotRing (v : FinPlace F) (m : ℕ) :=
  integers v.Comp ⧸ (IsLocalRing.maximalIdeal (integers v.Comp) ^ levelOrd v m)

private def reduceFin (v : FinPlace F) (m : ℕ) :
    levelK n F 1 →* MGL n (QuotRing v m) :=
  (reduce n v.Comp (levelOrd v m)).comp <|
    ((eval v.toPlace).comp (levelK n F 1).subtype).codRestrict (maxK n v.Comp) <|
      fun x => mem_adelK.mp (levelK_le_adelK x.prop) v.toPlace

private lemma reduceFin_eq (v : FinPlace F) (hm : m ≠ 0) (x : levelK n F 1) :
    reduceFin v m x = 1 ↔ eval v.toPlace x.val ∈ levelAt n m v.toPlace := by
  rw [reduceFin, MonoidHom.comp_apply, reduce_eq_one, levelAt_finite hm v]
  rfl

private lemma ker_reduceFin (hm : m ≠ 0) (s : Finset (FinPlace F))
    (hs : ∀ v ∉ s, levelOrd v m = 0) :
    (MonoidHom.pi (fun v : s => reduceFin v.val m)).ker =
      (levelK n F m).subgroupOf (levelK n F 1) := by
  ext x
  constructor
  · intro hx
    refine mem_levelK_iff.mpr ⟨levelK_le_finGL _ x.prop, fun v => ?_⟩
    by_cases h : v ∈ s
    · exact (reduceFin_eq v hm x).mp (congrFun (MonoidHom.mem_ker.mp hx) ⟨v,h⟩)
    rw [levelAt_finite hm v, hs v h, congrK_zero]
    exact mem_adelK.mp (levelK_le_adelK x.prop) _
  · exact fun hx => funext fun v => (reduceFin_eq _ hm x).mpr (mem_levelK.mp hx _)

lemma levelK_index (n : ℕ) (F : Type) [Field F] [NumberField F] (hm : m ≠ 0) :
    0 < (levelK n F m).relIndex (levelK n F 1) ∧
    (levelK n F m).relIndex (levelK n F 1) ≤ m ^ (Module.finrank ℚ F * n * n) := by
  have hf : Set.Finite {v : FinPlace F | levelOrd v m ≠ 0} := eventually_levelOrd hm
  let s := hf.toFinset
  have hs (v) (hv : v ∉ s) : levelOrd v m = 0 := by simpa [s] using hv
  have (v : FinPlace F) : Finite (QuotRing v m) := integers.finite_quotient_pow ..
  rw [Subgroup.relIndex, ← ker_reduceFin hm s hs, Subgroup.index_ker]
  refine ⟨Nat.card_pos, ?_⟩
  apply (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
  rw [Nat.card_pi, pow_mul, pow_mul, ← prod_resCard_levelOrd hm s hs,
    ← Finset.prod_attach s, ← Finset.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro v _
  apply (Nat.card_le_card_of_injective _ Units.val_injective).trans
  rw [Matrix, Nat.card_fun, Nat.card_fun, Nat.card_fin, QuotRing, integers.card_quotient_pow]

lemma finLevel_relIndex :
    (finLevel n F m).relIndex (finLevel n F 1) =
      (levelK n F m).relIndex (levelK n F 1) :=
  Subgroup.relIndex_subgroupOf (levelK_le_finGL _)

end OAI.NumberTheory.Langlands.MGL
