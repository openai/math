module

public import OAI.NumberTheory.Langlands.PNT.AwayDiscBound.AwayDisc
public import OAI.NumberTheory.Langlands.PNT.Diff
import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Discriminant accounting
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.DiffEst

open Filter Module _root_.NumberField Finset Real
open scoped Place.CompAlgebra

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Inputs from local-global different theory. -/
class Inputs : Prop where
  finite (K : Type) [Field K] [NumberField K] :
    ∀ᶠ w : FinPlace K in cofinite, absDiffExp w.Comp = 0
  discr (K : Type) [Field K] [NumberField K] :
    (discr K).natAbs = ∏ᶠ w : FinPlace K, w.q ^ absDiffExp w.Comp
  absolute {K : Type} [Field K] [NumberField K] (w : FinPlace K) :
    absRamIndex w.Comp = w.absRamIdx
  unram {K : Type} [Field K] [NumberField K] (w : FinPlace K) (e : w.absRamIdx = 1) :
    absDiffExp w.Comp = 0
  diff_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (w : FinPlace K) :
    absDiffExp w.Comp ≤ w.absRamIdx * (1 + (finrank ℚ K).factorization w.p.val)

variable [Inputs]

private def Full (t : Finset (FinPlace K)) : Prop :=
  ∀ w, w ∉ t → absDiffExp w.Comp = 0

private theorem exists_full (s : Finset (FinPlace K)) :
    ∃ t, s ⊆ t ∧ Full t := by
  classical
  have h := mem_cofinite.mp (Inputs.finite K)
  refine ⟨s ∪ h.toFinset, subset_union_left, ?_⟩
  intro w hw
  by_contra hne
  exact hw (mem_union_right _ (h.mem_toFinset.mpr hne))

variable {t : Finset (FinPlace K)}

private theorem abs_discr (ht : Full t) :
    (discr K).natAbs = ∏ w ∈ t, w.q ^ absDiffExp w.Comp := by
  rw [Inputs.discr]
  refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
  by_contra hw'
  exact hw (by dsimp only; rw [ht _ hw', pow_zero])

private theorem log_discr (ht : Full t) :
    ∑ w ∈ t, absDiffExp w.Comp * log w.q = finrank ℚ K * logRD K := by
  rw [logRD, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne'),
    ← Int.cast_abs, ← Nat.cast_natAbs, abs_discr ht, Nat.cast_prod, log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · exact fun w _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ w.q_pos.ne')

private theorem sum_le_discr (t : Finset (FinPlace K)) :
    ∑ w ∈ t, absDiffExp w.Comp * log w.q ≤ finrank ℚ K * logRD K := by
  obtain ⟨t',h,h'⟩ := exists_full t
  rw [← log_discr h']
  exact sum_le_sum_of_subset_of_nonneg h (fun w _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast w.q_pos)))

private theorem diff_factor (p : Nat.Primes) :
    finrank ℚ K * pDiff K p =
      ∑ w ∈ FinPlace.placesOver K p, (absDiffExp w.Comp : ℝ) * w.resDeg := by
  obtain ⟨t,h,h'⟩ := exists_full (FinPlace.placesOver K p)
  have he : FinPlace.placesOver K p = t.filter (fun w => w.p = p) := by
    ext w
    simp only [mem_filter, FinPlace.mem_placesOver]
    exact ⟨fun hw => ⟨h (by simpa),hw⟩, And.right⟩
  rw [pDiff, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne'),
    abs_discr h', Nat.factorization_prod (fun w _ => pow_ne_zero _ w.q_pos.ne'),
    Finsupp.finsetSum_apply, Nat.cast_sum, he, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [w.q_eq, Nat.factorization_pow, Nat.factorization_pow, w.p.prop.factorization,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases h : w.p = p
  · subst p
    simp
  · simp [h, show w.p.val ≠ p.val from fun he => h (Subtype.ext he)]

omit [Inputs] in
private theorem fiber_sum (v : FinPlace F) :
    ∑ w ∈ v.over (algebraMap F K), (w.ramIdx F : ℝ) * w.inertiaDeg F = finrank F K := by
  rw [sum_subtype (p := fun w => w.restrict (algebraMap F K) = v) _ (by simp)]
  exact_mod_cast v.sum_ramIdx_mul_inertiaDeg K

/-- Charge a sum to the upstairs different. -/
theorem charge (s : Finset (FinPlace F)) (b : FinPlace F → ℝ) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ v ∈ s, ∀ w : FinPlace K, w.restrict (algebraMap F K) = v →
      b v * w.ramIdx F ≤ c * absDiffExp w.Comp) :
    ∑ v ∈ s, b v * log v.q ≤ c * finrank ℚ F * logRD K := by
  classical
  apply le_of_mul_le_mul_right _ (show 0 < (finrank F K : ℝ) from Nat.cast_pos.mpr finrank_pos)
  calc
    _ ≤ ∑ v ∈ s, ∑ w ∈ v.over (algebraMap F K),
          c * ((absDiffExp w.Comp : ℝ) * log w.q) := by
      rw [sum_mul]
      refine sum_le_sum fun v hv => ?_
      rw [← fiber_sum v, mul_sum]
      refine sum_le_sum fun w hw => ?_
      have e := (w.mem_over _ _).mp hw
      have l : 0 ≤ w.inertiaDeg F * log v.q :=
        mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast v.q_pos))
      rw [← FinPlace.q_pow_inertiaDeg e, Nat.cast_pow, log_pow]
      linear_combination mul_le_mul_of_nonneg_right (h v hv w e) l
    _ ≤ c * (finrank ℚ K * logRD K) := by
      rw [← sum_biUnion, ← mul_sum]
      · exact mul_le_mul_of_nonneg_left (sum_le_discr _) hc
      · intro v _ u _ hne
        exact disjoint_left.mpr fun w hv hu =>
          hne (((w.mem_over _ _).mp hv).symm.trans ((w.mem_over _ _).mp hu))
    _ = _ := by rw [← finrank_mul_finrank ℚ F K, Nat.cast_mul]; ring

theorem ram {v : FinPlace F} {w : FinPlace K}
    (h : w.restrict (algebraMap F K) = v) :
    ramIndex v.Comp w.Comp = w.ramIdx F := by
  have : Fact (w.restrict (algebraMap F K) = v) := ⟨h⟩
  have he := absRamIndex_mul v.Comp w.Comp
  rwa [Inputs.absolute, Inputs.absolute, ← FinPlace.absRamIdx_mul h,
    mul_right_inj' v.absRamIdx_pos.ne'] at he

theorem tower {v : FinPlace F} {w : FinPlace K}
    (h : w.restrict (algebraMap F K) = v) :
    absDiffExp w.Comp =
      diffExp v.Comp w.Comp + w.ramIdx F * absDiffExp v.Comp := by
  have : Fact (w.restrict (algebraMap F K) = v) := ⟨h⟩
  rw [absDiffExp_tower v.Comp, ram h]

theorem mono (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] : logRD F ≤ logRD K := by
  obtain ⟨s,-,hs⟩ := exists_full (∅ : Finset (FinPlace F))
  apply le_of_mul_le_mul_left _ (show 0 < (finrank ℚ F : ℝ) from Nat.cast_pos.mpr finrank_pos)
  rw [← log_discr hs]
  refine (charge s _ zero_le_one ?_).trans_eq (by rw [one_mul])
  intro v _ w h
  rw [tower h, Nat.cast_add, Nat.cast_mul, one_mul, mul_comm]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem sum_ram [IsGalois F K] (s : Finset (FinPlace F))
    (hs : ∀ v ∈ s, ¬ v.Unram K) :
    ∑ v ∈ s, log v.q ≤ 2 * finrank ℚ F * logRD K := by
  simpa using charge s (fun _ => 1) (by norm_num) (K := K) (c := 2) (by
    intro v hv w h
    have hn : w.ramIdx F ≠ 1 := mt (FinPlace.unram_iff h).mpr (hs v hv)
    rw [tower h, one_mul]
    have hp := w.ramIdx_pos F
    have : Fact (w.restrict (algebraMap F K) = v) := ⟨h⟩
    have hd := diffExp_add_one v.Comp w.Comp
    rw [ram h] at hd
    norm_cast
    omega)

omit [Inputs] in
private theorem idx (w : FinPlace K) : w.absRamIdx = w.ramIdx ℚ := by
  simpa using (FinPlace.absRamIdx_mul (w := w) (K := ℚ) rfl).symm

private theorem d_le {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (w : FinPlace B) (f : A →+* B) :
    absDiffExp (w.restrict f).Comp ≤ absDiffExp w.Comp := by
  let := f.toAlgebra
  rw [tower (F := A) (v := w.restrict f) (w := w) rfl]
  exact le_add_left (Nat.le_mul_of_pos_left _ (w.ramIdx_pos A))

private theorem same [IsGalois ℚ K] {v w : FinPlace K} (h : v.p = w.p) :
    absDiffExp v.Comp = absDiffExp w.Comp ∧ v.ramIdx ℚ = w.ramIdx ℚ := by
  have he : v.restrict (algebraMap ℚ K) = w.restrict (algebraMap ℚ K) := by
    rw [FinPlace.restrict_rat, FinPlace.restrict_rat, h]
  obtain ⟨σ,rfl⟩ := FinPlace.exists_smul_eq he
  refine ⟨le_antisymm ?_ (d_le v σ.symm.toRingHom), by simp⟩
  conv_lhs => rw [← inv_smul_smul σ v]
  exact d_le (σ • v) _

private theorem p_diff [IsGalois ℚ K] (v : FinPlace K) :
    pDiff K v.p = (absDiffExp v.Comp : ℝ) / absRamIndex v.Comp := by
  rw [Inputs.absolute, idx, eq_div_iff (Nat.cast_ne_zero.mpr (v.ramIdx_pos ℚ).ne')]
  apply mul_left_cancel₀ (show (finrank ℚ K : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr finrank_pos.ne')
  rw [← mul_assoc, diff_factor, ← fiber_sum (FinPlace.ratEquiv.symm v.p),
    FinPlace.over_rat, FinPlace.p_ratEquiv_symm, sum_mul, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨h1,h2⟩ := same (show w.p = v.p by simpa using hw)
  have eq : w.inertiaDeg ℚ = w.resDeg := by
    simpa using (FinPlace.resDeg_mul (K := ℚ) (w := w) rfl)
  rw [h1,h2,eq]
  ring

theorem laws : PDiffLaws where
  logRD_eq_sum {K} _ _ {s} h := by
    classical
    have hf : Full (s.biUnion (FinPlace.placesOver K)) := by
      intro w hw
      apply Inputs.unram
      rw [idx]
      refine h _ ?_ w rfl
      rw [FinPlace.p_restrict]
      exact fun hs => hw (mem_biUnion.mpr ⟨_,hs,by simp⟩)
    apply mul_left_cancel₀ (show (finrank ℚ K : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr finrank_pos.ne')
    rw [← log_discr hf, sum_biUnion, mul_sum]
    · refine sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, diff_factor, sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [w.q_eq, show w.p = p by simpa using hw, Nat.cast_pow, log_pow, mul_assoc]
    · intro p _ q _ hn
      refine disjoint_left.mpr fun w hp hq => hn ?_
      simp at hp hq
      exact hp.symm.trans hq
  pDiff_eq := p_diff
  pDiff_le K _ _ _ p := by
    obtain ⟨v,rfl⟩ := FinPlace.p_surjective (K := K) p
    rw [p_diff, Inputs.absolute, div_le_iff₀ (Nat.cast_pos.mpr v.absRamIdx_pos), mul_comm]
    exact_mod_cast Inputs.diff_le v

omit [Inputs] in
private theorem log_nonneg_p (p : Nat.Primes) : 0 ≤ log p.val :=
  log_nonneg (by exact_mod_cast p.prop.pos)

omit [Inputs] in
private theorem sum_log_le (n : ℕ) (s : Finset Nat.Primes) :
    ∑ p ∈ s, (n.factorization p.val : ℝ) * log p.val ≤ log n := by
  let t := s.image Subtype.val
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  let f (p : ℕ) := (n.factorization p : ℝ) * log p
  calc
    _ = ∑ p ∈ t, f p := (sum_image Subtype.val_injective.injOn).symm
    _ ≤ ∑ p ∈ t ∪ n.factorization.support, f p := by
      refine sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => ?_)
      by_cases h : p = 0
      · simp [f,h]
      · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    _ = _ := (sum_subset subset_union_right (fun p _ hp => by
      simp [f,Finsupp.notMem_support_iff.mp hp])).symm

private theorem partial_sum [IsGalois ℚ K] (s : Finset Nat.Primes) (b : ℕ)
    (h : ∀ p ∈ s, (finrank ℚ K).factorization p.val = b.factorization p.val) :
    ∑ p ∈ s, pDiff K p * log p.val ≤ log b + ∑ p ∈ s, log p.val := by
  let := laws
  refine le_trans ?_ (add_le_add_left (sum_log_le b s) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  refine (mul_le_mul_of_nonneg_right (pDiff_le K p) (log_nonneg_p p)).trans_eq ?_
  rw [h p hp]
  ring

theorem disc : DiscBound where
  upper {K} _ _ _ {s} h := by
    let := laws
    rw [logRD_eq_sum h]
    exact partial_sum _ _ (fun _ _ => rfl)
  mono {K L} _ _ _ _ f := by
    let := f.toAlgebra
    exact mono ..

theorem away : AwayDiscBound where
  away {K} _ _ _ {s} h p v hv b k hd := by
    let := laws
    have h' : UnramifiedOutside K (insert p (s.erase p)) := by
      intro w hw
      apply h
      simp only [mem_insert, mem_erase, not_or] at hw
      exact fun e => hw.2 ⟨hw.1,e⟩
    rw [logRD_eq_sum h', sum_insert (notMem_erase _ _), ← pDiff_eq v, hv, add_assoc]
    refine add_le_add le_rfl ((partial_sum _ _ ?_).trans
      (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q _ _ => log_nonneg_p q))))
    intro q hq
    have hn : b * p.val ^ k ≠ 0 := hd ▸ finrank_pos.ne'
    rw [hd, Nat.factorization_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      Nat.factorization_pow, p.prop.factorization]
    simp [show p.val ≠ q.val from
      fun e => (mem_erase.mp hq).1 (Subtype.ext e.symm)]

end OAI.NumberTheory.Langlands.PNT.DiffEst
