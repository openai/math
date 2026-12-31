module

public import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.Place.LogProduct
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Minimal budget

Product formula bound. A matrix nonzero along the ultrafilter has a minimum
budget: the log-size divisor. In particular a nonzero matrix with a degree-zero
budget has no slack.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Mat

open Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}
variable {X Y Z W : Space s} {M M' : Mat X Y F}


/-! ### Product formula -/

lemma size_scalar (a : s.ι → F) (i) (v : Place F) :
    (scalar a).size i v = v.abv (a i) :=
  le_antisymm (size_le (v.abv.nonneg _) (fun _ _ ↦ le_rfl))
    ((scalar a).entry_le_size i v () ())

lemma logSize_scalar (a : s.ι → F) (i) (v : Place F) :
    (scalar a).logSize i v = Real.log (v.abv (a i)) / s.K i := by
  rw [logSize,size_scalar]

lemma total_logSize_scalar (a : s.ι → F) (i) : total ((scalar a).logSize i) = 0 := by
  simp only [total,logSize_scalar,← mul_div_assoc,tsum_div_const,Place.tsum_weight_log_abv,zero_div]

lemma logSize_vanish {i} (h : M i = 0) : M.logSize i = 0 := by
  funext v
  simp [logSize,size_eq_zero.mpr h]

private lemma exists_entry {i} (h : M i ≠ 0) : ∃ y x, M i y x ≠ 0 := by
  by_contra! q
  exact h (Matrix.ext q)

lemma raster_logSize (M : Mat X Y F) (i) : Raster (s.K i) (M.logSize i) := by
  by_cases h : M i = 0
  · rw [logSize_vanish h]
    exact .zero
  constructor
  · obtain ⟨y,x,hx⟩ := exists_entry h
    have he (a : F) : ∀ᶠ v : Place F in cofinite, v.abv a ≤ 1 := by
      by_cases ha : a = 0
      · simp [ha]
      exact (Place.eventually_abv_eq_one ha).mono fun _ hv ↦ hv.le
    have he' : ∀ᶠ v : Place F in cofinite, ∀ y x, v.abv (M i y x) ≤ 1 :=
      eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦ he _
    apply (eventually_cofinite (p := fun v ↦ M.logSize i v = 0)).mp
    filter_upwards [he',Place.eventually_abv_eq_one hx] with v hv hv'
    have hz : M.size i v = 1 :=
      le_antisymm (size_le zero_le_one hv) (hv'.symm.trans_le (M.entry_le_size i v y x))
    simp [logSize,hz]
  · intro v
    obtain ⟨y,x,q⟩ := size_attained h v
    rw [exp_logSize h]
    exact ⟨_,q⟩

lemma total_logSize_nonneg (M : Mat X Y F) (i) : 0 ≤ total (M.logSize i) := by
  by_cases h : M i = 0
  · rw [logSize_vanish h,total_zero]
  obtain ⟨y,x,hx⟩ := exists_entry h
  rw [← total_logSize_scalar (fun _ ↦ M i y x) i]
  refine total_mono (raster_logSize ..).finite (raster_logSize ..).finite (fun v ↦ ?_)
  rw [logSize_scalar,logSize]
  exact div_le_div_of_nonneg_right (Real.log_le_log (v.abv.pos hx) (entry_le_size ..))
    (Nat.cast_nonneg _)

private lemma total_abs_le {N} {a : Point F} (ha : Raster N a) (h : 0 ≤ total a) :
    total |a| ≤ total a⁺ + total a⁺ := by
  apply (le_add_of_nonneg_right h).trans
  rw [← total_add ha.abs.finite ha.finite,
      posPart_def, ← total_add (ha.sup Raster.zero).finite (ha.sup Raster.zero).finite]
  exact total_mono (ha.abs.add ha).finite ((ha.sup .zero).add (ha.sup .zero)).finite (fun v ↦ by
    change |a v| + a v ≤ max (a v) 0 + max (a v) 0
    rcases le_total (a v) 0 with h|h
    · simp [abs_of_nonpos h,max_eq_right h]
    · rw [abs_of_nonneg h,max_eq_left h])

/-! ### Admissibility -/

lemma Fits.logSize_le_raw (h : M.Fits d) : ∀ᶠ i in s.U, M i ≠ 0 → M.logSize i ≤ d i :=
  Eventually.mono h fun _ hi hn v ↦ (logSize_le hn v _).mpr (hi v)

lemma Fits.posPart (h : M.Fits d) : ∀ᶠ i in s.U, (M.logSize i)⁺ ≤ (d i)⁺ := by
  filter_upwards [h.logSize_le_raw] with i hi
  by_cases hn : M i = 0
  · rw [logSize_vanish hn,posPart_zero]
    exact posPart_nonneg _
  · exact sup_le_sup (hi hn) le_rfl

lemma Admissible.pos_bound (h : M.Admissible) :
    ∃ C, ∀ᶠ i in s.U, total (M.logSize i)⁺ ≤ C := by
  obtain ⟨_, -, d, rd, hd⟩ := h
  obtain ⟨C,hC⟩ := rd.valid.bound
  refine ⟨C,?_⟩
  filter_upwards [hC,rd.valid.raster,hd.posPart] with i hi hr hd
  exact le_trans (total_mono ((M.raster_logSize i).sup .zero).finite hr.abs.finite
    (le_trans hd (sup_le (le_abs_self _) (abs_nonneg _)))) hi

lemma valid_logSize (h : ∃ C, ∀ᶠ i in s.U, total (M.logSize i)⁺ ≤ C) :
    Valid M.logSize := by
  obtain ⟨C,hC⟩ := h
  exact ⟨.of_forall M.raster_logSize, C+C, hC.mono fun i hi ↦
    (total_abs_le (M.raster_logSize i) (M.total_logSize_nonneg i)).trans (add_le_add hi hi)⟩

lemma admissible_iff : M.Admissible ↔
    X.grade = Y.grade ∧ ∃ C, ∀ᶠ i in s.U, total (M.logSize i)⁺ ≤ C :=
  ⟨fun h ↦ ⟨h.grade,h.pos_bound⟩,
    fun h ↦ ⟨_,h.1,_,(valid_logSize h.2).isRep,M.fits_logSize⟩⟩

lemma Admissible.rep (h : M.Admissible) : Rep M.divisor M.logSize :=
  (valid_logSize h.pos_bound).isRep

lemma Admissible.budget (h : M.Admissible) : M.Budget M.divisor :=
  ⟨h.grade,_,h.rep,M.fits_logSize⟩

lemma Admissible.deg (h : M.Admissible) : 0 ≤ M.divisor.deg :=
  ge_of_tendsto' h.rep.deg M.total_logSize_nonneg

lemma Budget.divisor_le (h : M.Budget m) (hn : ∀ᶠ i in s.U, M i ≠ 0) :
    M.divisor ≤ m := by
  obtain ⟨d,rd,hd⟩ := h.witness
  exact h.admissible.rep.le rd (hn.mp hd.logSize_le_raw)

lemma Admissible.budget_iff (h : M.Admissible) (hn : ∀ᶠ i in s.U, M i ≠ 0) :
    M.Budget m ↔ M.divisor ≤ m :=
  ⟨fun hb ↦ hb.divisor_le hn,h.budget.mono⟩

lemma Budget.deg (h : M.Budget m) (hn : ∀ᶠ i in s.U, M i ≠ 0) : 0 ≤ m.deg :=
  h.admissible.deg.trans (deg_mono (h.divisor_le hn))

lemma Budget.eq (h : M.Budget m) (hn : ∀ᶠ i in s.U, M i ≠ 0) (hm : m.deg ≤ 0) :
    M.divisor = m :=
  eq_of_deg_le (h.divisor_le hn) (hm.trans h.admissible.deg)

lemma Admissible.atMost_iff (h : M.Admissible) (hn : ∀ᶠ i in s.U, M i ≠ 0)
    (v : Place F) (c : ℝ) : (M.atPlace v).AtMost c ↔ M.divisor.coeff v ≤ c := by
  refine ⟨fun hc ↦ le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_,(h.budget.atMost _).mono⟩
  apply le_of_tendsto (h.rep.coeff v)
  filter_upwards [hc r hr,hn] with i hi hn
  exact (logSize_le hn v _).mpr (by simpa only [norm_atPlace] using hi)

lemma Admissible.divisor_congr (h : M.Admissible) (h' : ∀ᶠ i in s.U, M i = M' i) :
    M.divisor = M'.divisor :=
  (h.rep.congr (h'.mono fun i hi ↦ funext fun _ ↦ by simp only [logSize,size,hi])).unique
    (h.congr h').rep

lemma divisor_vanish (h : ∀ᶠ i in s.U, M i = 0) : M.divisor = 0 :=
  (Rep.zero.congr (h.mono fun _ hi ↦ (logSize_vanish hi).symm)).of_eq

/-! ### Scalar matrices -/

variable {a b : s.ι → F}

lemma scalar_ne (hn : ∀ᶠ i in s.U, a i ≠ 0) : ∀ᶠ i in s.U, scalar a i ≠ 0 :=
  hn.mono fun _ hi h ↦ hi (congrArg (fun m ↦ m () ()) h)

lemma Admissible.deg_scalar (h : (scalar a).Admissible) : (scalar a).divisor.deg = 0 :=
  tendsto_nhds_unique h.rep.deg (by simp [total_logSize_scalar])

lemma Admissible.divisor_mul (h : (scalar a).Admissible) (h' : (scalar b).Admissible)
    (ha : ∀ᶠ i in s.U, a i ≠ 0) (hb : ∀ᶠ i in s.U, b i ≠ 0) :
    (scalar (a*b)).divisor = (scalar a).divisor + (scalar b).divisor :=
  (h.budget.scalar_mul h'.budget).eq
    (scalar_ne ((ha.and hb).mono fun _ hi ↦ mul_ne_zero hi.1 hi.2))
    (by simp [h.deg_scalar,h'.deg_scalar])

lemma logSize_inv (a : s.ι → F) : (scalar a⁻¹).logSize = -(scalar a).logSize := by
  funext i v
  simp [logSize_scalar,map_inv₀,Real.log_inv,neg_div]

lemma Admissible.budget_inv (h : (scalar a).Admissible) :
    (scalar a⁻¹).Budget (-(scalar a).divisor) :=
  ⟨rfl,_,by rw [logSize_inv]; exact h.rep.neg, fits_logSize (scalar a⁻¹)⟩

lemma Admissible.inv (h : (scalar a).Admissible) : (scalar a⁻¹).Admissible :=
  h.budget_inv.admissible

lemma Admissible.divisor_inv (h : (scalar a).Admissible) :
    (scalar a⁻¹).divisor = -(scalar a).divisor := by
  apply h.inv.rep.unique
  rw [logSize_inv]
  exact h.rep.neg

lemma budget_scalar_const (s : Scale) (x : F) :
    (scalar (s := s) (fun _ ↦ x)).Budget 0 := by
  by_cases hx : x = 0
  · subst x
    exact budget_zero (X := .unit s) (Y := .unit s) rfl _
  have h := eventually_cofinite.mp (Place.eventually_abv_eq_one hx)
  apply budget_of_finite rfl h.toFinset Rep.zero
  · intro v _
    rw [coeff_zero]
    exact AtMost.of_bounded (v.abv x) (.of_forall fun _ _ _ ↦ (norm_atPlace ..).le)
  · exact .of_forall fun i v hv _ _ ↦ by simpa [scalar_apply] using
      (show v.abv x = 1 by simpa using hv).le

lemma divisor_scalar_const (s : Scale) (x : F) :
    (scalar (s := s) (fun _ ↦ x)).divisor = 0 := by
  by_cases hx : x = 0
  · subst x
    exact divisor_vanish (.of_forall fun _ ↦ rfl)
  exact (budget_scalar_const s x).eq (scalar_ne (.of_forall fun _ ↦ hx)) (by simp)

end Mat

end OAI.NumberTheory.Langlands.OC
