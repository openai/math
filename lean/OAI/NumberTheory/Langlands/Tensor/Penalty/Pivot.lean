module

public import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Echelon pivot

For a lower unitriangular `U`, choose turning weights and a change
of rows so that the resulting matrix is upper unitriangular. Turning
cannot increase sum of squares, and if it fixes the weights then `U`
itself has entry charges bounded by differences of weights.

Uses completions of initial column segments by standard basis
vectors, maximizing a weighted determinant.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty

namespace Pivot

open Finset Matrix

variable {ι K : Type} [Fintype ι] [LinearOrder ι] [Field K] {τ : Tariff K}
variable {U : Matrix ι ι K} {g : ι → ℝ}

lemma charge_sign (τ : Tariff K) (u : ℤˣ) : τ.charge (↑(u : ℤ)) = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma charge_det (hτ : τ.side = 0) (M : Matrix ι ι K) (f g : ι → ℝ)
    (h : ∀ i j, τ.charge (M i j) ≤ ↑(g j - f i)) :
    τ.charge M.det ≤ ↑((∑ j, g j) - ∑ i, f i) := by
  rw [det_apply']
  refine τ.charge_sum_nonarch hτ fun σ _ => ?_
  rw [τ.charge_mul, charge_sign, zero_add, τ.charge_prod, ← Equiv.sum_comp σ f,
    ← sum_sub_distrib, WithBot.coe_sum]
  exact sum_le_sum fun _ _ => h _ _

lemma cramer_unit (M : Matrix ι ι K) (hm : IsUnit M.det) (j k : ι) :
    (M.updateCol j fun i => if i = k then 1 else 0).det = M⁻¹ j k * M.det := by
  convert det_updateCol_sum M j (fun l => M⁻¹ l k) using 3
  · ext i
    simp_rw [smul_eq_mul, mul_comm _ (M _ _)]
    rw [← Matrix.mul_apply, M.mul_nonsing_inv hm, one_apply]

/-- The input shear. -/
structure Good (τ : Tariff K) (U : Matrix ι ι K) : Prop where
  side : τ.side = 0
  lower : ∀ i j, i < j → U i j = 0
  unit : ∀ i, U i i = 1
  bound : ∀ i j, τ.charge (U i j) ≤ 0

lemma Good.det (hu : Good τ U) : U.det = 1 := by
  rw [det_of_isLowerTriangular U (fun _ _ h => hu.lower _ _ h)]
  simp [hu.unit]

lemma Good.unit_det (hu : Good τ U) : IsUnit U.det := hu.det ▸ isUnit_one

lemma Good.inv_bound (hu : Good τ U) (i j : ι) : τ.charge (U⁻¹ i j) ≤ 0 := by
  have e := charge_det hu.side (U.updateCol i fun k => if k = j then 1 else 0)
    (fun _ => 0) (fun _ => 0) fun k l => by
      rw [sub_self, WithBot.coe_zero, updateCol_apply]
      split
      · split <;> simp
      · exact hu.bound k l
  simpa [cramer_unit U hu.unit_det, hu.det] using e

structure Echelon (τ : Tariff K) (U A : Matrix ι ι K) (g f : ι → ℝ) : Prop where
  fee : ∀ i j, τ.charge (A i j) ≤ ↑(g j - f i)
  upper : ∀ i j, j ≤ i → (A * U) i j = if i = j then 1 else 0

variable {A : Matrix ι ι K} {f : ι → ℝ}

lemma Echelon.sum (ha : Echelon τ U A g f) (hu : Good τ U) :
    ∑ i, f i ≤ ∑ i, g i := by
  have h : A.det = 1 := by
    rw [← mul_one A.det, ← hu.det, ← det_mul, hu.det]
    rw [det_of_isUpperTriangular]
    · simp [ha.upper _ _ le_rfl]
    · intro i j h
      change j < i at h
      rw [ha.upper _ _ h.le, ite_eq_right h.ne']
  simpa [h, ← WithBot.coe_zero] using charge_det hu.side A f g ha.fee

lemma Echelon.hinge (ha : Echelon τ U A g f) (hu : Good τ U) (t : ℝ) :
    ∑ i, max (f i) t ≤ ∑ i, max (g i) t := by
  let B : Matrix ι ι K := of fun i j => if t ≤ f i then A i j else U⁻¹ i j
  refine Echelon.sum (A := B) ⟨fun i j => ?_, fun i j h => ?_⟩ hu
  · dsimp [B]
    split
    next h =>
      rw [max_eq_left h]
      exact (ha.fee i j).trans (WithBot.coe_le_coe.mpr
        (sub_le_sub_right (le_max_left ..) _))
    next h =>
      rw [max_eq_right (le_of_not_ge h)]
      exact (hu.inv_bound i j).trans (WithBot.coe_le_coe.mpr
        (sub_nonneg.mpr (le_max_right ..)))
  · by_cases hi : t ≤ f i
    · simpa [Matrix.mul_apply, B, hi] using ha.upper i j h
    · simpa [Matrix.mul_apply, B, hi, one_apply] using
        congrArg (fun M => M i j) (U.nonsing_inv_mul hu.unit_det)

section
omit [LinearOrder ι]

/-- Integrate a hinge inequality, by exact trapezoid rule on the finite set
of breakpoints. -/
lemma sq_le (he : ∑ i, f i = ∑ i, g i)
    (hm : ∀ t, ∑ i, max (f i) t ≤ ∑ i, max (g i) t) :
    ∑ i, f i ^ 2 ≤ ∑ i, g i ^ 2 := by
  let s := insert 0 (univ.image f ∪ univ.image g)
  have fs (i) : f i ∈ s := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have gs (i) : g i ∈ s := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  let m (u : ι → ℝ) (t : ℝ) := ∑ i, (max (u i) t - t) ^ 2
  have key : ∀ t ∈ s, m f t ≤ m g t := by
    intro t ht
    by_contra! h
    obtain ⟨a, ha, ham⟩ := exists_max_image (s.filter (fun t => m g t < m f t)) id
      ⟨t, mem_filter.mpr ⟨ht, h⟩⟩
    have bad := (mem_filter.mp ha).2
    have hn : (s.filter (a < ·)).Nonempty := by
      by_contra hh
      have hi (i) : f i ≤ a := le_of_not_gt fun lt => hh ⟨_, mem_filter.mpr ⟨fs i, lt⟩⟩
      have : m f a = 0 := sum_eq_zero fun i _ => by simp [max_eq_right (hi i)]
      rw [this] at bad
      exact bad.not_ge (sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨b,hb,hbm⟩ := exists_min_image _ id hn
    obtain ⟨bs,ab⟩ := mem_filter.mp hb
    have good : m f b ≤ m g b := le_of_not_gt fun e =>
      ab.not_ge (ham _ (mem_filter.mpr ⟨bs,e⟩))
    have eqn (u : ι → ℝ) (hu : ∀ i, u i ∈ s) :
        m u a = m u b + (b-a) * ((∑ i, max (u i) a) + (∑ i, max (u i) b) - ∑ _i : ι, (a+b)) := by
      unfold m
      rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_or_gt (u i) a with e|e
      · rw [max_eq_right e, max_eq_right (e.trans ab.le)]
        ring
      · have ee : b ≤ u i := hbm _ (mem_filter.mpr ⟨hu i,e⟩)
        rw [max_eq_left e.le, max_eq_left ee]
        ring
    apply bad.not_ge
    rw [eqn f fs, eqn g gs]
    exact add_le_add good (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (add_le_add (hm _) (hm _)) _) (sub_nonneg.mpr ab.le))
  obtain ⟨a,ha,ham⟩ := exists_min_image s id ⟨0,mem_insert_self ..⟩
  have low (u : ι → ℝ) (hu : ∀ i, u i ∈ s) :
      m u a = (∑ i, u i ^ 2) + (∑ _i : ι, a^2) - (2*a) * ∑ i, u i := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : a ≤ u i := ham _ (hu i)
    rw [max_eq_left e]
    ring
  simpa only [low f fs, low g gs, he, sub_le_sub_iff_right, add_le_add_iff_right] using key a ha

end

/-- Complete columns indexed by `s` with standard basis vectors. -/
def frame (U : Matrix ι ι K) (s : Finset ι) (c : ι → ι) : Matrix ι ι K :=
  of fun i j => if j ∈ s then U i j else if i = c j then 1 else 0

lemma frame_id (hu : Good τ U) (s : Finset ι) : (frame U s id).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [frame, hu.unit]
  · intro i j lt
    change i < j at lt
    simp [frame, hu.lower _ _ lt, lt.ne]

lemma frame_swap (hu : Good τ U) {i k : ι} (h : i < k) :
    τ.charge (frame U (univ.filter (· ≤ i)) (Equiv.swap i k)).det = τ.charge (U k i) := by
  let c := Equiv.swap i k
  let B := frame U (univ.filter (· ≤ i)) c
  have ed : (B.submatrix c id).det = U k i := by
    rw [det_of_isLowerTriangular, prod_eq_single i]
    · simp [B, frame, c]
    · intro j _ hj
      simp only [submatrix_apply, B, frame, id_eq, of_apply, mem_filter, mem_univ, true_and]
      split
      next l =>
        rw [show c j = j from Equiv.swap_apply_of_ne_of_ne hj (l.trans_lt h).ne, hu.unit]
      · simp
    · simp
    · intro a b lt
      change a < b at lt
      simp only [submatrix_apply, B, frame, id_eq, of_apply, mem_filter, mem_univ, true_and]
      split
      next l =>
        rw [show c a = a from Equiv.swap_apply_of_ne_of_ne (lt.trans_le l).ne
          ((lt.trans_le l).trans h).ne, hu.lower _ _ lt]
      · rw [ite_eq_right (c.injective.ne lt.ne)]
  rw [← ed, det_permute, τ.charge_mul, charge_sign, zero_add]

end Pivot
end OAI.NumberTheory.Langlands.Tensor.Penalty

namespace OAI.NumberTheory.Langlands.Tensor.Penalty

namespace Pivot

open Finset Matrix

variable {ι K : Type} [Fintype ι] [LinearOrder ι] [Field K] {τ : Tariff K}
variable {U : Matrix ι ι K} {g : ι → ℝ}

structure Optimal (τ : Tariff K) (U : Matrix ι ι K) (g : ι → ℝ)
    (s : Finset ι) (v : ℝ) : Prop where
  bound : ∀ c, τ.charge (frame U s c).det ≤ ↑(v + ∑ j ∈ sᶜ, g (c j))
  eq : ∃ c, τ.charge (frame U s c).det = ↑(v + ∑ j ∈ sᶜ, g (c j))

lemma exists_optimal (hu : Good τ U) (g : ι → ℝ) (s : Finset ι) :
    ∃ v, Optimal τ U g s v := by
  let fee (c : ι → ι) := ∑ j ∈ sᶜ, g (c j)
  let w c := τ.charge (frame U s c).det + ↑(-fee c)
  obtain ⟨c,-,hc⟩ := exists_max_image univ w (singleton_nonempty id |>.mono (subset_univ _))
  have h : ⊥ < w c := lt_of_lt_of_le (by simp [w, frame_id hu]) (hc id (mem_univ _))
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h.ne'
  have undo (d) : w d + ↑(fee d) = τ.charge (frame U s d).det := by
    simp [w, add_assoc, ← WithBot.coe_add]
  refine ⟨v, fun d => ?_, c, ?_⟩
  · rw [← undo, WithBot.coe_add, hv]
    gcongr
    exact hc d (mem_univ d)
  · rw [← undo, WithBot.coe_add, hv]

variable {v : ℝ}

lemma opt_empty (hu : Good τ U) (hv : Optimal τ U g ∅ v) : v = - ∑ i, g i := by
  have l := hv.bound id
  rw [frame_id hu, τ.charge_one, ← WithBot.coe_zero, WithBot.coe_le_coe,
    compl_empty] at l
  obtain ⟨c,hc⟩ := hv.eq
  have h := charge_det hu.side (frame U ∅ c) g (fun j => g (c j)) fun i j => by
    by_cases e : i = c j <;> simp [frame, e]
  rw [hc, compl_empty, WithBot.coe_le_coe] at h
  dsimp only [id] at l
  linarith

lemma opt_full (hu : Good τ U) (hv : Optimal τ U g univ v) : v = 0 := by
  obtain ⟨c,hc⟩ := hv.eq
  have e : frame U univ c = U := by ext; simp [frame]
  simpa [e, hu.det] using hc.symm

lemma pivot_row {s : Finset ι} {i : ι} (hi : i ∈ s)
    (hv : Optimal τ U g s v) {w} (hw : Optimal τ U g (s.erase i) w) :
    ∃ a : ι → K, (∀ j, τ.charge (a j) ≤ ↑(g j - (v-w))) ∧
    ∀ j ∈ s, ∑ k, a k * U k j = if i = j then 1 else 0 := by
  obtain ⟨c,hc⟩ := hv.eq
  let B := frame U s c
  have hb : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    rw [show (frame U s c).det = 0 from e, τ.charge_zero] at hc
    exact WithBot.coe_ne_bot hc.symm
  refine ⟨fun k => B⁻¹ i k, fun j => ?_, fun j hj => ?_⟩
  · let d := Function.update c i j
    have e : frame U (s.erase i) d =
        B.updateCol i (fun k => if k = j then 1 else 0) := by
      ext k l
      by_cases h : l = i <;> simp [frame, B, d, h]
    have spend : ∑ l ∈ (s.erase i)ᶜ, g (d l) = g j + ∑ l ∈ sᶜ, g (c l) := by
      have : (s.erase i)ᶜ = insert i sᶜ := by ext; simp
      rw [this, sum_insert (by simpa), show d i = j from Function.update_self ..]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have : l ≠ i := fun e => mem_compl.mp hl (e ▸ hi)
      simp [d, this]
    have h := hw.bound d
    rw [spend, e, cramer_unit B hb, τ.charge_mul, hc] at h
    refine (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (h.trans ?_)
    rw [← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (by linarith)
  · have h := congrArg (fun M => M i j) (B.nonsing_inv_mul hb)
    simpa [Matrix.mul_apply, one_apply, B, frame, hj] using h

def pref (i : ι) := univ.filter (· ≤ i)

@[simp] lemma mem_pref (i j : ι) : i ∈ pref j ↔ i ≤ j := by simp [pref]

def diff (v : Finset ι → ℝ) (i : ι) := v (pref i) - v ((pref i).erase i)

lemma diff_sum (v : Finset ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s) :
    ∑ i ∈ s, diff v i = v s - v ∅ := by
  induction s using Finset.induction_on_max_value (fun x : ι => x) with
  | empty => simp
  | insert i s hi him ih =>
    have e : pref i = insert i s := by
      ext j
      rw [mem_pref]
      exact ⟨hs _ (mem_insert_self ..) j, fun h =>
        (mem_insert.mp h).elim le_of_eq (him j)⟩
    have hsmall : ∀ k ∈ s, ∀ j, j ≤ k → j ∈ s := by
      intro k hk j l
      have lt : j < i := l.trans_lt ((him k hk).lt_of_ne (fun h => hi (h ▸ hk)))
      exact (mem_insert.mp (hs k (mem_insert_of_mem hk) _ l)).resolve_left lt.ne
    rw [sum_insert hi, ih hsmall, diff, e, erase_insert hi]
    ring

lemma diff_fixed (hu : Good τ U) {v : Finset ι → ℝ}
    (hv : ∀ s, Optimal τ U g s (v s)) (h : diff v = g) (k i : ι) :
    τ.charge (U k i) ≤ ↑(g i - g k) := by
  rcases lt_trichotomy k i with l|rfl|l
  · simp [hu.lower _ _ l]
  · simp [hu.unit]
  let s := pref i
  have eqv := diff_sum v s (fun x hx y hy =>
    (mem_pref ..).mpr (hy.trans ((mem_pref ..).mp hx)))
  rw [h, opt_empty hu (hv _)] at eqv
  let c := Equiv.swap i k
  have hk : k ∈ sᶜ := by simpa [s]
  have spend : ∑ j ∈ sᶜ, g (c j) = (∑ j ∈ sᶜ, g j) - g k + g i := by
    rw [← sum_erase_add _ _ hk, ← sum_erase_add _ g hk, add_sub_cancel_right,
      show c k = i by simp [c]]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have : i < j := by simpa [s] using (mem_erase.mp hj).2
    rw [show c j = j from Equiv.swap_apply_of_ne_of_ne this.ne' (mem_erase.mp hj).1]
  rw [← frame_swap hu l]
  refine ((hv s).bound c).trans (WithBot.coe_le_coe.mpr ?_)
  rw [spend]
  linarith only [eqv, sum_compl_add_sum s g]

lemma good_pivot (hu : Good τ U) (g : ι → ℝ) :
    ∃ (f : ι → ℝ) (A : Matrix ι ι K), Echelon τ U A g f ∧
    ∑ i, f i = ∑ i, g i ∧ (∑ i, f i ^ 2) ≤ ∑ i, g i ^ 2 ∧
    (f = g → ∀ i j, τ.charge (U i j) ≤ ↑(g j - g i)) := by
  choose v hv using exists_optimal hu g
  choose a ha he using fun i => pivot_row (i := i) (s := pref i) (by simp) (hv _) (hv _)
  have eh : Echelon τ U (of a) g (diff v) :=
    ⟨ha, fun i j l => he i j ((mem_pref ..).mpr l)⟩
  have eq : ∑ i, diff v i = ∑ i, g i := by
    rw [diff_sum _ _ (by simp), opt_empty hu (hv _), opt_full hu (hv _)]
    ring
  exact ⟨_, _, eh, eq, sq_le eq (eh.hinge hu), diff_fixed hu hv⟩

end Pivot

variable {ι K : Type} [Fintype ι] [Field K]

/-- Certificate relative to a shear `U` and a height order `w`. -/
structure Pivoted (τ : Tariff K) (w : ι → ℝ) (U : Matrix ι ι K)
    (g f : ι → ℝ) (A : Matrix ι ι K) : Prop where
  fee : ∀ i j, τ.charge (A i j) ≤ ↑(g j - f i)
  diag : ∀ i, (A * U) i i = 1
  rise : ∀ i j, (A * U) i j ≠ 0 → w i ≤ w j
  sum : ∑ i, f i = ∑ i, g i
  sq_le : ∑ i, f i ^ 2 ≤ ∑ i, g i ^ 2
  fixed : f = g → ∀ i j, τ.charge (U i j) ≤ ↑(g j - g i)

theorem exists_pivoted {τ : Tariff K} (hτ : τ.side = 0)
    {w : ι → ℝ} (hw : Function.Injective w) {U : Matrix ι ι K}
    (hd : ∀ i, U i i = 1) (ht : ∀ i j, U i j ≠ 0 → w j ≤ w i)
    (hb : ∀ i j, τ.charge (U i j) ≤ 0) (g : ι → ℝ) :
    ∃ f A, Pivoted τ w U g f A := by
  let := LinearOrder.lift' w hw
  have hu : Pivot.Good τ U := by
    refine ⟨hτ, fun i j l => ?_, hd, hb⟩
    by_contra h
    exact l.not_ge (ht _ _ h)
  obtain ⟨f,A,he,hs,hq,hf⟩ := Pivot.good_pivot hu g
  refine ⟨f,A,he.fee,fun i => ?_,fun i j n => ?_,hs,hq,hf⟩
  · simp [he.upper i i le_rfl]
  · change i ≤ j
    by_contra! l
    exact n ((he.upper _ _ l.le).trans (ite_eq_right l.ne'))

end OAI.NumberTheory.Langlands.Tensor.Penalty
