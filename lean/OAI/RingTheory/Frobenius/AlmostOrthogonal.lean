module

public import Mathlib.Algebra.CharP.Frobenius
public import OAI.RingTheory.Frobenius.DerivationBound
public import OAI.RingTheory.Frobenius.Reindex
import Mathlib.Algebra.CharP.Basic

/-!
# Nearly orthogonal p-bases

A complete nonarchimedean normed field of finite p-rank admits a p-basis
with bound arbitrarily close to one. We can begin with a given orthogonal
p-independent family, or more generally increase an existing bound by an
arbitrarily small amount when extending. The new elements can lie in a
specified dense set.

For the key one-step construction we work inside a degree-`p` extension
of the current p-span. Normalize the coordinate derivation so that its
norm is almost one there and it sends some generator to itself. Powers
of this generator are eigenvectors. On their span, `1 - (D - i)^(p-1)`
projects onto the eigenspace of the prime-field scalar `i`. Its norm
gives the new distortion bound.

For a prescribed generator, subtract its component of eigenvalue zero.
After rescaling the derivation, this translate is an eigenvector of
eigenvalue one. This is the construction in `PMonomialBound.extend_sub`.
-/

public section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

/-! ## Prime-field eigenvalues and almost orthogonality -/

section Eigen

variable {E : Type*} [NormedField E] [IsUltrametricDist E]
  {p : ℕ} [Fact p.Prime] [CharP E p] {t : ℝ}

omit [IsUltrametricDist E] in
private theorem fermat_diff {i j : Fin p} (h : j ≠ i) :
    ((j.val : E) - i.val) ^ (p - 1) = 1 := by
  have hne : (j.val : E) - i.val ≠ 0 :=
    sub_ne_zero.mpr fun he =>
      h (Fin.ext (CharP.natCast_injOn_Iio E p j.isLt i.isLt he))
  apply mul_right_cancel₀ hne
  rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos p), one_mul]
  change frobenius E p _ = _
  rw [map_sub, map_natCast, map_natCast]

/-- For a sum of eigenvectors with distinct eigenvalues in the prime field, the
distance to its component of eigenvalue `i` is controlled by applying `D - i`. -/
theorem norm_sum_sub_eigenvector_le
    {F : Type*} [FunLike F E E] [AddMonoidHomClass F E E] (D : F)
    (x : Fin p → E) (s : AddSubgroup E)
    (ht : 1 ≤ t) (hD : ∀ z ∈ s, ‖D z‖ ≤ t * ‖z‖)
    (hx : ∀ j, x j ∈ s) (heig : ∀ j, D (x j) = j.val * x j) (i : Fin p) :
    ‖(∑ j, x j) - x i‖ ≤ t ^ (p - 2) * ‖D (∑ j, x j) - i.val * ∑ j, x j‖ := by
  let w (n : ℕ) (j : Fin p) : ℤ := ((j.val : ℤ) - i.val) ^ n
  let y (n : ℕ) := ∑ j, w n j • x j
  have hy (n : ℕ) : y (n + 1) = D (y n) - i.val * y n := by
    simp only [y, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, heig]
    simp only [w, zsmul_eq_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast]
    rw [pow_succ', mul_assoc, sub_mul, mul_left_comm (j.val : E)]
  have hbd (n : ℕ) : ‖y (n + 1)‖ ≤ t ^ n * ‖y 1‖ := by
    induction n with
    | zero => rw [pow_zero, one_mul, zero_add]
    | succ n ih =>
      rw [hy, pow_succ', mul_assoc]
      refine Ultrametric.sub ?_ ?_
      · have hm : y (n + 1) ∈ s := s.sum_mem fun j _ => s.zsmul_mem (hx j) _
        exact (hD _ hm).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans ht))
      · exact Ultrametric.mul ((IsUltrametricDist.norm_natCast_le_one E _).trans ht) ih
  have hp : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  have hid : (∑ j, x j) - y (p - 1) = x i := by
    simp only [y, w, ← Finset.sum_sub_distrib, zsmul_eq_mul, Int.cast_pow,
      Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [sub_self, zero_pow hp, zero_mul, sub_zero]
    · intro j _ hji
      rw [fermat_diff hji, one_mul, sub_self]
  rw [← hid, sub_sub_cancel, ← show y 0 = ∑ j, x j by simp [y, w], ← hy]
  rw [show p - 1 = p - 2 + 1 by omega]
  exact hbd _

/-- If `D` is bounded by `t ≥ 1` on the subgroup containing the eigenvectors,
each eigenspace component has norm at most `t ^ (p - 1)` times the norm of the sum. -/
theorem norm_eigenvector_le
    {F : Type*} [FunLike F E E] [AddMonoidHomClass F E E] (D : F)
    (x : Fin p → E) (s : AddSubgroup E)
    (ht : 1 ≤ t) (hD : ∀ z ∈ s, ‖D z‖ ≤ t * ‖z‖)
    (hx : ∀ j, x j ∈ s) (heig : ∀ j, D (x j) = j.val * x j) (i : Fin p) :
    ‖x i‖ ≤ t ^ (p - 1) * ‖∑ j, x j‖ := by
  have h := norm_sum_sub_eigenvector_le D x s ht hD hx heig i
  rw [norm_sub_rev] at h
  apply Ultrametric.norm_le _ (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht))
  refine h.trans ?_
  have := (Fact.out : p.Prime).one_lt
  rw [show p - 1 = p - 2 + 1 by omega, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans ht) _)
  exact Ultrametric.sub (hD _ (s.sum_mem fun j _ => hx j))
    (Ultrametric.mul ((IsUltrametricDist.norm_natCast_le_one E _).trans ht) le_rfl)

end Eigen

/-- After scaling an operator bounded on a set, one can arrange simultaneously
an eigenvector of eigenvalue `1` there and norm bound `t`, for any `t > 1`. -/
theorem exists_rescaling_with_fixed_point
    {E : Type*} [NormedField E] {t : ℝ}
    (D : E → E) (s : Set E)
    (hD : ∃ a : ℝ, ∀ z ∈ s, ‖D z‖ ≤ a * ‖z‖)
    (hne : ∃ z ∈ s, D z ≠ 0) (ht : 1 < t) :
    ∃ y ∈ s, y ≠ 0 ∧ ∃ c, c * D y = y ∧ ∀ z ∈ s, ‖c * D z‖ ≤ t * ‖z‖ := by
  obtain ⟨a, ha⟩ := hD
  obtain ⟨w, hw, hw'⟩ := hne
  have ne {z} (hz : z ∈ s) (hne : D z ≠ 0) : 0 < ‖z‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    have := ha 0 hz
    rw [norm_zero, mul_zero, norm_le_zero_iff] at this
    exact hne this
  let r := (fun z => ‖D z‖ / ‖z‖) '' s
  have hb : BddAbove r := by
    refine ⟨max a 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact div_le_of_le_mul₀ (norm_nonneg _) (le_max_right _ _)
      ((ha _ hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hw0 := div_pos (norm_pos_iff.mpr hw') (ne hw hw')
  have hr0 : 0 < sSup r := hw0.trans_le (le_csSup hb ⟨w, hw, rfl⟩)
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ :=
    exists_lt_of_lt_csSup (show r.Nonempty from ⟨_, w, hw, rfl⟩)
      (div_lt_self hr0 ht)
  have ht0 := zero_lt_one.trans ht
  have hy0 : 0 < ‖D y‖ / ‖y‖ := (div_pos hr0 ht0).trans hy'
  have hyD : D y ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_div] at hy0
    exact lt_irrefl _ hy0
  refine ⟨y, hy, norm_pos_iff.mp (ne hy hyD), y / D y, div_mul_cancel₀ _ hyD, ?_⟩
  intro z hz
  rw [norm_mul, norm_div, ← inv_div, inv_mul_le_iff₀ hy0, ← mul_assoc]
  by_cases h : D z = 0
  · rw [h, norm_zero]
    exact mul_nonneg (mul_nonneg hy0.le ht0.le) (norm_nonneg _)
  rw [← div_le_iff₀ (ne hz h)]
  exact le_trans (le_csSup hb ⟨z, hz, rfl⟩) ((div_lt_iff₀ ht0).mp hy').le

/-! ## Extending a p-independent family -/

variable {ι κ E : Type*} [Finite ι] [Finite κ] [NormedField E]
variable {p : ℕ} {a b t : ℝ} {x : ι → E}

theorem pMonomialBound_of_isEmpty [IsEmpty ι] (p : ℕ) (x : ι → E) : PMonomialBound p x 1 := by
  intro c e
  rw [pMonomial_of_isEmpty, pSum_of_isEmpty _ _ e, mul_one, one_mul]

open Function in
theorem PMonomialBound.subfamily [NeZero p]
    (hb : PMonomialBound p x b) (f : κ → ι) (hf : Injective f) : PMonomialBound p (x ∘ f) b := by
  intro c e
  have hj : Injective (fun d : κ → Fin p => extend f d 0) := by
    intro d d' h
    funext i
    simpa only [hf.extend_apply] using congrFun h (f i)
  have h := hb (extend (fun d => extend f d 0) c 0) (extend f e 0)
  rwa [pSum_extend x c hf, pMonomial_extend x e hf, hj.extend_apply] at h

theorem PMonomialBound.reindex [NeZero p]
    (hb : PMonomialBound p x b) (f : κ ≃ ι) : PMonomialBound p (x ∘ f) b :=
  hb.subfamily f f.injective

open Set

section Spectral

variable [IsUltrametricDist E] [Fact p.Prime] [CharP E p]
  (L : Subfield E) (hL : pField p (range x) ≤ L)
  (ht : 1 ≤ t) (D : AbsoluteDerivation (RingHom.id E))
  (hD : ∀ q ∈ L, ‖D q‖ ≤ t * ‖q‖)
  (hDx : ∀ q ∈ pField p (range x), D q = 0)
  {y : E} (hy : y ∈ L) (hDy : D y = y)

include hL ht hD hDx hy hDy

/-- Estimates on the decomposition into powers of an eigenvector. -/
private theorem estimates (z : E) (c : (Option ι → Fin p) → E)
    (hz : pSum p (Option.elim' y x) c = z) :
    (∀ i : Fin p, ‖pSum p x (fun e => c (Option.elim' i e)) * y ^ i.val‖
      ≤ t ^ (p - 1) * ‖z‖) ∧
      ∃ u ∈ pField p (range x), ‖z - u‖ ≤ t ^ (p - 2) * ‖D z‖ := by
  let r (i : Fin p) := pSum p x (fun e => c (Option.elim' i e))
  let w (i : Fin p) := r i * y ^ i.val
  have hr (i) : r i ∈ pField p (range x) := mem_pField_range.mpr ⟨_, rfl⟩
  have hm (i) : w i ∈ L := L.mul_mem (hL (hr i)) (L.pow_mem hy _)
  have hp (n : ℕ) : D (y ^ n) = n * y ^ n := by
    rw [D.leibniz_pow, hDy, RingHom.id_apply, mul_assoc, ← pow_succ]
    cases n with
    | zero => simp
    | succ => rfl
  have he (i : Fin p) : D (w i) = i.val * w i := by
    unfold w
    rw [D.leibniz, hDx _ (hr i), zero_mul, add_zero, RingHom.id_apply, hp, mul_left_comm]
  rw [pSum_option_elim'] at hz
  rw [← show ∑ i, w i = z from hz]
  constructor
  · exact norm_eigenvector_le D w L.toAddSubgroup ht hD hm he
  · have hw : w 0 = r 0 := by simp [w]
    refine ⟨w 0, hw.symm ▸ hr 0, ?_⟩
    simpa using norm_sum_sub_eigenvector_le D w L.toAddSubgroup ht hD hm he 0

/-- Adjoining a good eigenvector yields a controlled p-monomial bound. -/
theorem PMonomialBound.adjoin_eigenvector (hb : PMonomialBound p x b) :
    PMonomialBound p (Option.elim' y x) (b * t ^ (p - 1)) := by
  intro c d
  obtain ⟨i, e, rfl⟩ : ∃ i e, d = Option.elim' i e :=
    ⟨d none, d ∘ some, by funext j; cases j <;> rfl⟩
  rw [mul_assoc b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((estimates L hL ht D hD hDx hy hDy _ c rfl).1 i) hb.pos.le)
  rw [pMonomial_option_elim', ← mul_assoc, norm_mul, norm_mul (pSum ..), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb (fun e => c (Option.elim' i e)) e) (norm_nonneg _)

private theorem translate (hb : PMonomialBound p x b) (z : E)
    (hz : z ∉ pField p (range x)) (hzL : z ∈ L)
    (hzy : z ∈ pField p (range (Option.elim' y x))) :
    ∃ u ∈ pField p (range x), PMonomialBound p (Option.elim' (z - u) x)
      (b * (t ^ (p - 2) * t) ^ (p - 1)) := by
  obtain ⟨c, hc⟩ := mem_pField_range.mp hzy
  obtain ⟨u, hu, he⟩ := (estimates L hL ht D hD hDx hy hDy z c hc).2
  have hne : D z ≠ 0 := by
    intro heq
    rw [heq, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at he
    exact hz (he.symm ▸ hu)
  let α := (z - u) / D z
  have hα : ‖α‖ ≤ t ^ (p - 2) := by
    unfold α
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
  refine ⟨u, hu, hb.adjoin_eigenvector L hL (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) ht)
    (α • D) ?_ ?_ (L.sub_mem hzL (hL hu)) ?_⟩
  · intro q hq
    rw [AbsoluteDerivation.smul_apply, smul_eq_mul, mul_assoc]
    exact Ultrametric.mul hα (hD q hq)
  · intro q hq
    rw [AbsoluteDerivation.smul_apply, hDx q hq, smul_zero]
  · rw [AbsoluteDerivation.smul_apply, smul_eq_mul, map_sub, hDx _ hu, sub_zero]
    exact div_mul_cancel₀ _ hne

end Spectral

variable [Fact p.Prime] [CharP E p]

private theorem exchange (hx : IsPIndependent p x) {y z : E}
    (hy : y ∉ pField p (range x))
    (hyz : y ∈ pField p (range (Option.elim' z x))) :
    z ∈ pField p (range (Option.elim' y x)) := by
  by_contra hz
  have hm : ∀ i, Option.elim' z (Option.elim' y x) i ∈
      pField p (range (Option.elim' z x)) := by
    rintro (_ | (_ | i))
    · exact subset_pField ⟨none, rfl⟩
    · exact hyz
    · exact subset_pField ⟨some i, rfl⟩
  have hle := ((hx.option hy).option hz).card_le_of_mem hm
  let := Fintype.ofFinite ι
  simp [Nat.card_eq_fintype_card] at hle

variable [IsUltrametricDist E] [CompleteSpace E]

open Filter Topology in
/-- Extend by a translate of a prescribed generator. -/
theorem PMonomialBound.extend_sub (hb : PMonomialBound p x b) (hx : IsPIndependent p x)
    (hf : pRank p E ≠ ⊤) (hba : b < a)
    {z : E} (hz : z ∉ pField p (range x)) :
    ∃ u ∈ pField p (range x), IsPIndependent p (Option.elim' (z - u) x) ∧
      PMonomialBound p (Option.elim' (z - u) x) a := by
  obtain ⟨t, ht, hcost⟩ : ∃ t : ℝ, 1 < t ∧ b * (t ^ (p - 2) * t) ^ (p - 1) < a := by
    have hc : Continuous (fun t : ℝ => b * (t ^ (p - 2) * t) ^ (p - 1)) :=
      continuous_const.mul (((continuous_id'.pow _).mul continuous_id').pow _)
    have he := hc.continuousWithinAt (x := 1) (s := Ioi 1)
    exact (eventually_mem_nhdsWithin.and
      (he.eventually (gt_mem_nhds (a := a) (by simpa using hba)))).exists
  let L := pField p (range (Option.elim' z x))
  have hL : pField p (range x) ≤ L := by
    apply pField_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  have hzL : z ∈ L := subset_pField ⟨none, rfl⟩
  obtain ⟨n, w, hw⟩ := (hx.option hz).exists_extend hf
  let D := hw.partialDerivative (Sum.inl none)
  have hcx : (pField p (range x)).toSubring ≤ D.constants := by
    apply pField_le_subring (fun q => D.apply_pow_charP_eq_zero p q)
    rintro _ ⟨i, rfl⟩
    exact hw.partialDerivative_of_ne (i := Sum.inl none) (j := Sum.inl (some i)) (by simp)
  have hDz : D z = 1 := hw.partialDerivative_self (Sum.inl none)
  obtain ⟨r, hr⟩ := exists_derivation_bound_of_finite_pRank D hf
  obtain ⟨y, hy, hne, c, he, hD⟩ := exists_rescaling_with_fixed_point D L
    ⟨r, fun q _ => hr q⟩ ⟨z, hzL, hDz.symm ▸ one_ne_zero⟩ ht
  have hDx (q) (hq : q ∈ pField p (range x)) : (c • D) q = 0 := by
    rw [AbsoluteDerivation.smul_apply, show D q = 0 from hcx hq, smul_zero]
  have hyn : y ∉ pField p (range x) := fun h => hne (he.symm.trans (hDx y h))
  obtain ⟨u, hu, hbound⟩ := translate L hL ht.le (c • D) hD hDx hy he hb z hz hzL
    (exchange hx hyn hy)
  refine ⟨u, hu, hx.option ?_, hbound.mono hcost.le⟩
  intro hm
  have := (pField p (range x)).add_mem hm hu
  rw [sub_add_cancel] at this
  exact hz this

theorem PMonomialBound.extend_option (hb : PMonomialBound p x b) (hx : IsPIndependent p x)
    (hf : pRank p E ≠ ⊤) (hba : b < a)
    (L : Subfield E) (hL : pField p (range x) < L) :
    ∃ y ∈ L, IsPIndependent p (Option.elim' y x) ∧
      PMonomialBound p (Option.elim' y x) a := by
  obtain ⟨z, hzL, hz⟩ := exists_of_ssubset (show (pField p (range x) : Set E) ⊂ L from hL)
  obtain ⟨u, hu, h⟩ := hb.extend_sub hx hf hba hz
  exact ⟨_, L.sub_mem hzL (hL.le hu), h⟩

theorem exists_sub_pow_pMonomialBound (hr : pRank p E ≠ ⊤) (ha : 1 < a)
    {f : E} (hf : ∀ z, f ≠ z ^ p) :
    ∃ z : E, IsPIndependent p (fun _ : Fin 1 => f - z ^ p) ∧
      PMonomialBound p (fun _ : Fin 1 => f - z ^ p) a := by
  let x : Fin 0 → E := Fin.elim0
  have h : f ∉ pField p (range x) := by
    rw [range_eq_empty, pField_empty]
    exact fun ⟨z, hz⟩ => hf z hz.symm
  obtain ⟨u, hu, hi, hb⟩ := (pMonomialBound_of_isEmpty p x).extend_sub
    (isPIndependent_field_empty p x) hr ha h
  rw [range_eq_empty, pField_empty] at hu
  obtain ⟨z, hz⟩ := hu
  refine ⟨z, ?_⟩
  have he : (fun _ : Fin 1 => f - z ^ p) =
      Option.elim' (f - u) x ∘ finSuccEquiv 0 := by
    funext i
    rw [Function.comp_apply, Subsingleton.elim i 0, finSuccEquiv_zero,
      show z ^ p = u from hz]
    rfl
  rw [he]
  exact ⟨hi.reindex _, hb.reindex _⟩

variable {n : ℕ}

theorem PMonomialBound.extend_independent (hb : PMonomialBound p x b) (hx : IsPIndependent p x)
    (hf : pRank p E ≠ ⊤) (hle : (Nat.card ι : ℕ∞) + n ≤ pRank p E) (hba : b < a) :
    ∃ y : Fin n → E, IsPIndependent p (Sum.elim x y) ∧ PMonomialBound p (Sum.elim x y) a := by
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have he : Sum.elim x Fin.elim0 = x ∘ Equiv.sumEmpty ι (Fin 0) := by
      funext i
      cases i with
      | inl => rfl
      | inr j => exact j.elim0
    rw [he]
    exact ⟨hx.reindex _, (hb.mono hba.le).reindex _⟩
  | succ n ih =>
    have hlt : (Nat.card ι : ℕ∞) + n < pRank p E := by
      refine lt_of_lt_of_le ?_ hle
      exact_mod_cast Nat.lt_succ_self (Nat.card ι + n)
    obtain ⟨u, hbu, hua⟩ := exists_between hba
    obtain ⟨y, hy, hu⟩ := ih hlt.le hbu
    have hL : pField p (range (Sum.elim x y)) < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun he => ?_
      have h := (isPSpanning_iff_pField_eq_top.mpr he).pRank_le_card
      rw [Nat.card_sum, Nat.card_fin, Nat.cast_add] at h
      exact h.not_gt hlt
    obtain ⟨z, -, hz, ha⟩ := hu.extend_option hy hf hua ⊤ hL
    -- Reindex to restore the induction pattern
    let σ : (ι ⊕ Option (Fin n)) ≃ Option (ι ⊕ Fin n) :=
      { toFun := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
        invFun := Option.elim' (Sum.inr none) (Sum.map id some)
        left_inv := by rintro (_ | (_ | _)) <;> rfl
        right_inv := by rintro (_ | (_ | _)) <;> rfl }
    let τ := (Equiv.sumCongr (Equiv.refl ι) (finSuccEquiv n)).trans σ
    let w := Option.elim' z (Sum.elim x y) ∘ τ
    refine ⟨w ∘ Sum.inr, ?_⟩
    rw [show Sum.elim x (w ∘ Sum.inr) = w by funext i; cases i <;> rfl]
    exact ⟨hz.reindex τ, ha.reindex τ⟩

theorem PMonomialBound.extend (hb : PMonomialBound p x b) (hx : IsPIndependent p x)
    (h : pRank p E = (Nat.card ι : ℕ∞) + n) (hba : b < a) :
    ∃ y : Fin n → E, IsPBasis p (Sum.elim x y) ∧ PMonomialBound p (Sum.elim x y) a := by
  have hf : pRank p E ≠ ⊤ := by rw [h, ← Nat.cast_add]; exact ENat.natCast_ne_top _
  obtain ⟨y, hy, ha⟩ := hb.extend_independent hx hf h.ge hba
  refine ⟨y, hy.isPBasis ?_, ha⟩
  rw [h, Nat.card_sum, Nat.card_fin, Nat.cast_add]

variable {s : Set E}

theorem PMonomialBound.extend_mem (hb : PMonomialBound p x b) (hx : IsPIndependent p x)
    (h : pRank p E = (Nat.card ι : ℕ∞) + n) (hba : b < a) (hd : Dense s) :
    ∃ y : Fin n → E, IsPBasis p (Sum.elim x y) ∧ PMonomialBound p (Sum.elim x y) a ∧
      ∀ i, y i ∈ s := by
  obtain ⟨y, hy, ha⟩ := hb.extend hx h hba
  obtain ⟨u, hu, hlt⟩ := exists_between (div_pos zero_lt_one ha.pos)
  have hau : a * u < 1 := (lt_div_iff₀' ha.pos).mp hlt
  have hp (i) : 0 < u * ‖y i‖ :=
    mul_pos hu (norm_pos_iff.mpr (hy.ne_zero (Sum.inr i)))
  choose z hm he using fun i => hd.exists_dist_lt (y i) (hp i)
  have hc (i) : ‖Sum.elim x z i - Sum.elim x y i‖ ≤ u * ‖Sum.elim x y i‖ := by
    cases i with
    | inl =>
      rw [Sum.elim_inl, Sum.elim_inl, sub_self, norm_zero]
      exact mul_nonneg hu.le (norm_nonneg _)
    | inr j =>
      rw [← dist_eq_norm, dist_comm]
      exact (he j).le
  exact ⟨z, (ha.independent_of_close hy.independent hu.le hau hc).isPBasis hy.pRank_eq.le,
    ha.of_close hu.le hau hc, hm⟩

/-- A dense subset contains a p-basis of distortion at most `a` for every `a > 1`. -/
theorem exists_isPBasis_pMonomialBound_mem (h : pRank p E = n) (ha : 1 < a) (hd : Dense s) :
    ∃ y : Fin n → E, IsPBasis p y ∧ PMonomialBound p y a ∧ ∀ i, y i ∈ s := by
  let x : Fin 0 → E := Fin.elim0
  have h' : pRank p E = (Nat.card (Fin 0) : ℕ∞) + n := by simpa using h
  obtain ⟨y, hy, hb, hm⟩ := (pMonomialBound_of_isEmpty p x).extend_mem
    (isPIndependent_field_empty p x) h' ha hd
  let e := (Equiv.emptySum (Fin 0) (Fin n)).symm
  exact ⟨y, hy.reindex e, hb.reindex e, hm⟩

/-- In finite p-rank there are p-bases with distortion arbitrarily close to one. -/
theorem exists_isPBasis_pMonomialBound (h : pRank p E = n) (ha : 1 < a) :
    ∃ y : Fin n → E, IsPBasis p y ∧ PMonomialBound p y a :=
  let ⟨y, hy, hb, _⟩ := exists_isPBasis_pMonomialBound_mem h ha dense_univ
  ⟨y, hy, hb⟩

end OAI.RingTheory.Frobenius
