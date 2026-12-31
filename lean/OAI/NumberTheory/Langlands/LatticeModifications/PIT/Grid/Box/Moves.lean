module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frame
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Box scale and translations

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Box

open Supply Filter Topology

variable (n : ℕ) (t : ℚ)

/-- Limit after rescaling by the overall span of the chips. -/
private abbrev tendency (a : ℕ → ℚ) (q : ℚ) : Prop :=
  Tendsto (fun k => a k / span k) atTop (𝓝 q)

private lemma span_grows : Tendsto (fun k => (span k : ℚ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id) ?_ tendsto_id)
  intro k
  exact Nat.le_mul_of_pos_right k k.factorial_pos

private lemma quotient (d : ℕ) (h : 0 < d) :
    tendency (fun k => (span k / d : ℕ)) (1 / d) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop d, span_grows.eventually (eventually_gt_atTop 0)]
    with k hk hp
  have hd : d ∣ span k := dvd_mul_of_dvd_right (Nat.dvd_factorial h hk) _
  rw [div_eq_div_iff (by positivity) hp.ne', one_mul]
  exact_mod_cast (Nat.div_mul_cancel hd).symm

private lemma limit_center : tendency (fun k => center k) (1 / 2) := by
  simpa [center] using quotient 2 (by decide)

private lemma limit_side :
    tendency (fun k => side n k) (1 / (4 * (n + 1))) := by
  simpa only [add_zero, tendency, side, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, add_div] using
    (quotient (4*(n+1)) (by omega)).add (tendsto_const_nhds.div_atTop span_grows (a := 1))

private lemma tiny : tendency (fun k => t * k.factorial) 0 := by
  have a : Tendsto (fun k : ℕ => t / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine a.congr fun k => ?_
  simp only [span, Nat.cast_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [mul_div_mul_right _ _ hk]

private lemma floor_exact {k b : ℕ} (ha : Aligned k t) (hp : 0 ≤ (b:ℚ) + t*k.factorial) :
    (⌊(b:ℚ) + t*k.factorial⌋₊ : ℚ) = b + t*k.factorial := by
  obtain ⟨z, rfl⟩ := ha
  have hz : ((z:ℚ) * mesh k) * k.factorial = z := by
    have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    unfold mesh; field_simp
  rw [hz, ← show (((b:ℤ)+z:ℤ):ℚ) = b+(z:ℚ) from by simp] at hp ⊢
  have h : 0 ≤ (b:ℤ) + z := by exact_mod_cast hp
  rw [← Int.toNat_of_nonneg h]
  rw [Int.cast_natCast, Nat.floor_natCast]

lemma count_exact (ht : 0 ≤ t) :
    ∀ᶠ k in atTop, (count k t : ℚ) = t * k.factorial := by
  filter_upwards [Aligned.eventually_aligned t] with k hk
  simpa [count] using floor_exact t hk (b := 0) (by positivity)

private lemma translate (a : ℕ → ℕ) (q : ℚ) (hq : 0 < q)
    (ha : tendency (fun k => a k) q) :
    (∀ᶠ k in atTop, (⌊(a k:ℚ) + t*k.factorial⌋₊ : ℚ) = a k + t*k.factorial) ∧
    tendency (fun k => (⌊(a k:ℚ) + t*k.factorial⌋₊ : ℚ)) q := by
  have h : tendency (fun k => (a k:ℚ) + t*k.factorial) q := by
    simpa only [add_zero, tendency, add_div] using ha.add (tiny t)
  refine and_iff_left_of_imp ?_ |>.mpr ?_
  · intro he
    refine h.congr' ?_
    filter_upwards [he] with k hk using congrArg (· / (span k:ℚ)) hk.symm
  · filter_upwards [Aligned.eventually_aligned t, h.eventually (lt_mem_nhds hq),
      span_grows.eventually (eventually_gt_atTop 0)] with k hk hp hpos
    exact floor_exact t hk ((div_pos_iff_of_pos_right hpos).mp hp).le

lemma width_exact : ∀ᶠ k in atTop, (width n k t : ℚ) = side n k + t*k.factorial :=
  (translate t _ _ (by positivity) (limit_side n)).1

private lemma limit_width :
    tendency (fun k => width n k t) (1 / (4*(n+1))) :=
  (translate t _ _ (by positivity) (limit_side n)).2

lemma total_exact : ∀ᶠ k in atTop, (total k t : ℚ) = center k + t*k.factorial :=
  (translate t _ _ (by norm_num) limit_center).1

private lemma limit_total :
    tendency (fun k => total k t) (1 / 2) :=
  (translate t _ _ (by norm_num) limit_center).2

/-- Room for compensation and for making prefixes. -/
lemma room : ∀ᶠ k in atTop, n * width n k t ≤ total k t ∧ total k t ≤ span k := by
  have h : (n:ℚ) * (1 / (4*(n+1))) < 1 / 2 := by
    field_simp
    linarith
  filter_upwards [
    ((limit_width n t).const_mul (n : ℚ)).eventually_lt (limit_total t) h,
    (limit_total t).eventually (gt_mem_nhds (by norm_num : (1:ℚ)/2 < 1)),
    span_grows.eventually (eventually_gt_atTop 0)] with k hk hq hp
  rw [← mul_div_assoc] at hk
  constructor
  · exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp hk).le
  · exact_mod_cast ((div_lt_one hp).mp hq).le

lemma ratio : Tendsto (fun k => (width n k t : ℝ) / side n k) atTop (𝓝 1) := by
  have hn : (1 : ℚ) / (4*(n+1)) ≠ 0 := by positivity
  have h := (limit_width n t).div (limit_side n) hn
  rw [div_self hn] at h
  have hr : Tendsto (fun k => (width n k t : ℚ) / side n k) atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [span_grows.eventually (eventually_gt_atTop 0)] with k hp
    exact div_div_div_cancel_right₀ hp.ne' _ _
  simpa [Function.comp_def] using
    (Rat.continuous_coe_real.tendsto _).comp hr

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Box

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Box

open Filter

variable {n k : ℕ} {t s r : ℚ} {v w : Fin (n+1) → ℚ}

lemma point_succ (x : idx n k t) (i : Fin n) :
    point n k t x i.succ = (chart n k t x i).val :=
  Fin.cons_succ _ _ _

lemma point_injective : Function.Injective (point n k t) := by
  intro x y h
  refine (chart ..).injective (funext fun i => Fin.ext ?_)
  rw [← point_succ, ← point_succ, h]

lemma sum_point (n : ℕ) (t : ℚ) :
    ∀ᶠ k in atTop, ∀ x : idx n k t,
      ∑ j, point n k t x j = total k t := by
  filter_upwards [room n t] with k hk
  intro x
  rw [Fin.sum_univ_succ]
  simp only [point, Fin.cons_zero, Fin.cons_succ]
  apply Nat.sub_add_cancel
  calc
    _ ≤ ∑ _i : Fin n, width n k t :=
      Finset.sum_le_sum fun i _ => (chart n k t x i).isLt.le
    _ ≤ _ := by simpa using hk.1

lemma point_le (n : ℕ) (t : ℚ) :
    ∀ᶠ k in atTop, ∀ x : idx n k t, ∀ j, point n k t x j ≤ span k := by
  filter_upwards [room n t, sum_point n t] with k hk hs
  intro x j
  refine le_trans ?_ hk.2
  rw [← hs x]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

variable {x : idx n k t} {y : idx n k s}

lemma Shifts.right_unique (h : Shifts n k v x y) {z : idx n k s}
    (h' : Shifts n k v x z) : y = z :=
  point_injective (funext fun i => (h i).symm.trans (h' i))

lemma Shifts.left_unique (h : Shifts n k v x y) {z : idx n k t}
    (h' : Shifts n k v z y) : x = z :=
  point_injective (funext fun i => add_right_cancel ((h i).trans (h' i).symm))

lemma Shifts.refl (x : idx n k t) : Shifts n k 0 x x :=
  fun i => by simp [count]

lemma Shifts.keys (h : Shifts n k v x y) :
    keys n k t x ⊆ keys n k s y := by
  intro j hj
  simp only [Box.keys, Finset.mem_filter] at hj ⊢
  rw [← h]
  exact ⟨hj.1, lt_of_lt_of_le hj.2 (Nat.le_add_right ..)⟩

/-- Eventual existence of shifted indices. -/
lemma moves (h : ∀ i, 0 ≤ v i) (hs : t + ∑ i, v i = s) :
    ∀ᶠ k in atTop, ∀ x : idx n k t, ∃ y : idx n k s, Shifts n k v x y := by
  filter_upwards [eventually_all.mpr (fun i => count_exact _ (h i)),
    width_exact n t, width_exact n s, total_exact t, total_exact s, sum_point n t,
    sum_point n s] with k hc wt ws tt ts pt ps
  have addW : width n k t + ∑ i, count k (v i) = width n k s := by
    apply_fun (Nat.cast : ℕ → ℚ)
    · simp only [Nat.cast_add, Nat.cast_sum, hc, wt, ws, ← Finset.sum_mul]
      rw [add_assoc, ← add_mul, hs]
    · exact Nat.cast_injective
  have addT : total k t + ∑ i, count k (v i) = total k s := by
    apply_fun (Nat.cast : ℕ → ℚ)
    · simp only [Nat.cast_add, Nat.cast_sum, hc, tt, ts, ← Finset.sum_mul]
      rw [add_assoc, ← add_mul, hs]
    · exact Nat.cast_injective
  intro x
  have fit (i : Fin n) :
      point n k t x i.succ + count k (v i.succ) < width n k s := by
    rw [point_succ, ← addW]
    exact add_lt_add_of_lt_of_le (chart n k t x i).isLt
      (Finset.single_le_sum (fun j _ => Nat.zero_le (count k (v j))) (Finset.mem_univ i.succ))
  let y := (chart n k s).symm (fun i => ⟨_, fit i⟩)
  have ok (i : Fin n) :
      point n k t x i.succ + count k (v i.succ) = point n k s y i.succ := by
    rw [point_succ y]
    simp only [y, Equiv.apply_symm_apply]
  refine ⟨y, ?_⟩
  intro i
  cases i using Fin.cases with
  | succ j => exact ok j
  | zero =>
    rw [← pt x, ← ps y, ← Finset.sum_add_distrib, Fin.sum_univ_succ,
      Fin.sum_univ_succ (point n k s y)] at addT
    simp only [ok, add_left_inj] at addT
    exact addT

lemma moves_seq (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (t s r : ℚ) :
    ∀ᶠ k in atTop, ∀ {x : idx n k t} {y : idx n k s} {z : idx n k r},
      Shifts n k v x y → Shifts n k w y z → Shifts n k (v + w) x z := by
  have add (i) : ∀ᶠ k in atTop, count k ((v + w) i) = count k (v i) + count k (w i) := by
    filter_upwards [count_exact _ (hv i), count_exact _ (hw i),
      count_exact _ (add_nonneg (hv i) (hw i))] with k h₁ h₂ h₃
    rw [add_mul, ← h₁, ← h₂] at h₃
    exact_mod_cast h₃
  filter_upwards [eventually_all.mpr add] with k hk
  intro x y z h g i
  rw [hk, ← add_assoc, h, g]

lemma keys_card (n : ℕ) (t : ℚ) :
    ∀ᶠ k in atTop, ∀ x : idx n k t, (keys n k t x).card = total k t := by
  filter_upwards [point_le n t, sum_point n t] with k hp hs
  intro x
  rw [keys, Finset.card_filter, Fintype.sum_prod_type, ← hs x]
  apply Finset.sum_congr rfl
  intro i _
  change ∑ j : Fin (span k), (if j.val < point n k t x i then 1 else 0) = _
  rw [← Finset.card_filter, Fin.card_filter_val_lt, min_eq_right (hp x i)]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Box
