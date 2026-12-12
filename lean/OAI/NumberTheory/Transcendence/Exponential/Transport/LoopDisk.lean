module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopHol
public import OAI.NumberTheory.Transcendence.Shared.TateAlgebra
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Disk holonomy as analytic transport

Poly growth; frame over closed disks; shift identity and functoriality of
the disk evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves PowerSeries

variable {α : Type*}

lemma Safe.ne {K : Type*} [NormedField K] {c : α → K} {x : K} (hx : Safe c x) (i : α) : x ≠ c i :=
  sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hx i)))

lemma Safe.shift {K : Type*} [NormedField K] [IsUltrametricDist K]
    {c : α → K} {x y : K} (hx : Safe c x) (h : ‖y - x‖ < 1) : Safe c y := by
  intro i
  have := IsUltrametricDist.norm_add_le_max (x-y) (y-c i)
  rw [sub_add_sub_cancel, norm_sub_rev x y] at this
  exact (le_max_iff.mp ((hx i).trans this)).resolve_left (not_le.mpr h)

variable {p : ℕ} [Fact p.Prime]
variable (n : ℕ) {c : α → ℂ_[p]} {x y : ℂ_[p]}

private lemma norm_sum_le {E ι : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {s : Finset ι} {f : ι → E} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ C)
    (fun _ _ ha hb => (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb))
    (by rwa [norm_zero]) h

lemma norm_coeff_dlog (hx : Safe c x) (i : α) (k : ℕ) :
    ‖coeff k (dlog x (c i))‖ ≤ 1 := by
  rw [coeff_dlog, norm_neg, norm_pow, norm_inv, norm_sub_rev]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (hx i))

lemma norm_coeff_frame (hx : Safe c x) (l : List α) (k : ℕ) :
    ‖coeff k (frame n c x l)‖ ≤ (k : ℝ) ^ l.length := by
  by_cases hl : (Bound.fin n).Allows l.length
  swap
  · rw [Series.apply_long _ hl, map_zero, norm_zero]
    positivity
  rw [frame, FormalHol.frame_apply _ _ hl]
  clear hl
  induction l generalizing k with
  | nil =>
    simp only [FormalHol.word, List.length_nil, pow_zero, coeff_one]
    split <;> simp
  | cons a l ih =>
    rw [FormalHol.word, Function.comp_apply, List.length_cons]
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, FormalHol.constantCoeff_prim, norm_zero]
      positivity
    | succ k =>
      rw [FormalHol.coeff_succ_prim, ← Nat.cast_add_one, norm_div, div_eq_mul_inv, pow_succ]
      refine mul_le_mul ?_ (PadicComplex.LogTheory.inv_norm_natCast_le p _ _) (by positivity) (by positivity)
      rw [coeff_mul]
      refine norm_sum_le (by positivity) (fun u hu => ?_)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_dlog hx a _)).trans <|
        (ih _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) _)
      rw [Finset.mem_antidiagonal] at hu; omega

open Filter
open scoped Topology

variable {r : ℝ} [hr : Fact (0 < r)]

private lemma restricted_of_bound {K : Type*} [NormedField K] {f : K⟦X⟧} {d : ℕ}
    (h : ∀ k : ℕ, ‖coeff k f‖ ≤ (k : ℝ)^d) (hr' : r < 1) :
    IsRestricted r f := by
  have hr'' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr.out]
  apply (PowerSeries.isRestricted_iff' r _).mpr
  exact squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.out.le _))
    (fun k => mul_le_mul_of_nonneg_right (h k) (pow_nonneg hr.out.le _))
    (summable_pow_mul_geometric_of_norm_lt_one d hr'').tendsto_atTop_zero
lemma restricted_frame (hx : Safe c x) (hr' : r < 1) (l : List α) :
    IsRestricted r (frame n c x l) :=
  restricted_of_bound (norm_coeff_frame n hx l) hr'

/-- Frame over the closed disk. -/
def diskFrame (hx : Safe c x) (hr' : r < 1) : TWords (Tate ℂ_[p] r) α n :=
  Series.of fun l => ⟨_,restricted_frame n hx hr' l⟩

variable (hx : Safe c x) (hr' : r < 1)

lemma diskFrame_forget (l) :
    Tate.forget (diskFrame n hx hr' l) = frame n c x l := by
  by_cases hl : (Bound.fin n).Allows l.length
  · erw [diskFrame, Series.of_apply _ hl]
    rfl
  rw [Series.apply_long _ hl, Series.apply_long _ hl, map_zero]

lemma map_diskFrame :
    Series.map Tate.forget.toRingHom (diskFrame n hx hr') = frame n c x := by
  ext l hl : 1
  rw [Series.map_apply]; exact diskFrame_forget n hx hr' l

lemma aug_diskFrame : Series.aug (diskFrame n hx hr') = 1 :=
  Tate.forget_injective (by rw [Series.aug_apply, diskFrame_forget, map_one]; exact aug_frame n c x)

lemma diskFrame_eval (hy : ‖y-x‖ ≤ r) (l) :
    Tate.eval hy (diskFrame n hx hr' l) = disk n c x y l := by
  rw [← (Tate.hasSum_eval _ _).tsum_eq, diskFrame_forget, disk_apply]
  simp [smul_eq_mul]

include hx
lemma hasSum_disk (hy : ‖y-x‖ < 1) (l) :
    HasSum (fun i => coeff i (frame n c x l) * (y-x)^i) (disk n c x y l) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hy
  let : Fact (0 < s) := ⟨lt_of_le_of_lt (norm_nonneg _) hs⟩
  have := Tate.hasSum_eval hs.le (diskFrame n hx hs' l)
  rw [diskFrame_eval, diskFrame_forget] at this
  simpa [smul_eq_mul] using this

lemma diskFrame_deriv (a : α) (l : List α) (hl : l.length < n) :
    (Tate.var + algebraMap ℂ_[p] _ (x - c a)) *
      Tate.derivation (diskFrame n hx hr' (a::l)) = diskFrame n hx hr' l := by
  apply Tate.forget_injective
  rw [map_mul, Tate.forget_derivation, diskFrame_forget, diskFrame_forget,
    map_add, Tate.forget_var, Tate.forget_algebraMap, frame,
    (FormalHol.flat_frame _).deriv_cons a l hl, Function.comp_apply,
    ← mul_assoc, mul_comm _ (dlog x _), dlog_mul (hx.ne a), one_mul]

private lemma flat_translate (hy : ‖y-x‖ ≤ r) :
    FormalHol.Flat (dlog y ∘ c)
      (Series.map Tate.forget.toRingHom
        (Series.map (Tate.translate hy).toRingHom (diskFrame n hx hr'))) where
  deriv_nil := by
    rw [← Series.aug_apply, Series.aug_map, Series.aug_map, aug_diskFrame]
    simp
  deriv_cons a l hl := by
    simp only [Series.map_apply, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    have h := diskFrame_deriv n hx hr' a l hl
    apply_fun Tate.translate hy at h
    rw [map_mul, map_add, Tate.translate_var, AlgHom.commutes,
      add_assoc, ← map_add, sub_add_sub_cancel, ← Tate.derivation_translate] at h
    apply_fun Tate.forget at h
    rw [map_mul, map_add, Tate.forget_var, Tate.forget_algebraMap, Tate.forget_derivation] at h
    rw [← h, ← mul_assoc, dlog_mul ((hx.shift (hy.trans_lt hr')).ne a), one_mul]

lemma translate_diskFrame (hy : ‖y-x‖ ≤ r) :
    Series.map (Tate.translate hy).toRingHom (diskFrame n hx hr') =
      diskFrame n (hx.shift (hy.trans_lt hr')) hr' *
        Series.map (algebraMap ℂ_[p] _) (disk n c x y) := by
  apply Series.map_injective (φ := Tate.forget.toRingHom) Tate.forget_injective
  rw [(flat_translate n hx hr' hy).factor, map_mul, map_diskFrame, frame]
  congr 1
  ext l hl : 1
  simp [Tate.constantCoeff_translate, diskFrame_eval]

lemma eval_diskFrame (hy : ‖y-x‖ ≤ r) :
    Series.map (Tate.eval hy).toRingHom (diskFrame n hx hr') = disk n c x y := by
  ext l hl
  simp [diskFrame_eval]

lemma disk_trans {z : ℂ_[p]} (hy : ‖y-x‖ < 1) (hz : ‖z-y‖ < 1) :
    disk n c y z * disk n c x y = disk n c x z := by
  obtain ⟨s,h,hs⟩ := exists_between (max_lt hy hz)
  let : Fact (0 < s) := ⟨by exact (norm_nonneg _).trans_lt ((le_sup_left).trans_lt h)⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp h.le
  have he := translate_diskFrame n hx hs h1
  apply_fun Series.map (Tate.eval h2).toRingHom at he
  rw [map_mul, eval_diskFrame] at he
  refine (Eq.trans ?_ he.symm).trans ?_
  · congr 1
    ext l hl; simp
  · ext l hl
    simp [Tate.eval_translate, show y-x+(z-y) = z-x by abel, diskFrame_eval]

lemma disk_mem (hy : ‖y-x‖ < 1) {K : Type*} [Field K] (ι : K →+* ℂ_[p])
    {A : Set ℂ_[p]} (hA : IsClosed A) (hι : ∀ u, ι u ∈ A)
    (hc : ∀ a, c a ∈ Set.range ι) (h₁ : x ∈ Set.range ι) (h₂ : y ∈ Set.range ι)
    (l) :
    disk n c x y l ∈ A := by
  obtain ⟨x,rfl⟩ := h₁
  obtain ⟨y,rfl⟩ := h₂
  choose d hd using hc
  have : c = ι ∘ d := funext (fun i => (hd i).symm)
  subst c
  refine hA.mem_of_tendsto (hasSum_disk n hx hy l) (Eventually.of_forall fun s => ?_)
  simpa only [map_sum, map_mul, map_pow, map_sub, ← map_frame, Series.map_apply, coeff_map]
    using hι (∑ i ∈ s, coeff i (frame n d x l) * (y-x)^i)

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
