module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZ

/-!
# An elementary three-letter polylogarithm, via series

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719. We will only need
confluence for certain words and give a direct proof with series.

Our polylogarithms are functions of a parameter t, with the three
letters corresponding to poles at 0, 1 and 1/t (the third letter
comes in many colors for combinatorial purposes). We use the power
series in the **endpoint** variable; here we give definitions,
bounds and continuity, including the asymptotic needed when the last
two poles merge. The differential formula comes later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-! ## Index encoding -/

variable {s : List ℕ}

@[simp] theorem code_nil : code [] = [] := rfl

theorem code_append (s t : List ℕ) : code (s ++ t) = code t ++ code s := by
  simp [code]

theorem code_singleton (k : ℕ) :
    code [k] = List.replicate (k-1) false ++ [true] := by
  simp [code]

@[simp] theorem code_count_true (s : List ℕ) : (code s).count true = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih => simp [code_append, code_singleton, ih, List.count_replicate]

theorem code_length (hs : ∀ k ∈ s, 0 < k) : (code s).length = s.sum := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append, code_singleton]
    simp [or_imp, forall_and] at hs
    simp
    rw [ih hs.1]
    omega

theorem code_end (s : List ℕ) : (code s).getLast? ≠ some false := by
  cases s with
  | nil => simp
  | cons k s =>
    rw [show k :: s = [k] ++ s from rfl, code_append, code_singleton, ← List.append_assoc]
    simp

theorem Admissible.code_head (hs : Admissible s) :
    (code s).head? ≠ some true := by
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k =>
    have := hs.2 k (by simp)
    rw [code_append, code_singleton, show k-1 = (k-2)+1 by omega, List.replicate_succ]
    simp

namespace Confluence

/-! ## Alphabet -/

inductive Letter
  | X
  | Y
  | Z (i : ℕ)
deriving DecidableEq

open Letter

abbrev W := List Letter

def merge : Letter → Bool
  | X => false
  | _ => true

def pureLetter : Bool → Letter
  | false => X
  | true => Y

def aux : Bool → Letter
  | false => X
  | true => Z 0

@[simp] theorem merge_aux (b : Bool) : merge (aux b) = b := by cases b <;> rfl
@[simp] theorem merge_false (a : Letter) : merge a = false ↔ a = X := by
  cases a <;> simp [merge]

def EndOK (w : W) : Prop := w.getLast? ≠ some X

structure Legal (w : W) : Prop where
  ok : EndOK w
  first : w.head? ≠ some Y

/-- The first run (until X) has no Y. -/
def Safe : W → Prop
  | [] => True
  | X :: _ => True
  | Y :: _ => False
  | Z _ :: w => Safe w

def IsPure (w : W) : Prop := ∀ i, Z i ∉ w

variable {w : W} {a : Letter} {v : List Bool}

@[simp] theorem legal_nil : Legal [] := ⟨by simp [EndOK], by simp⟩

theorem endOK_cons :
    EndOK (a :: w) ↔ EndOK w ∧ (w = [] → a ≠ X) := by
  cases w <;> simp [EndOK]

theorem legal_cons :
    Legal (a :: w) ↔ EndOK (a :: w) ∧ a ≠ Y := by
  exact ⟨fun h => ⟨h.ok, by simpa using h.first⟩,
    fun h => ⟨h.1, by simpa using h.2⟩⟩

theorem legal_aux (hv : v.getLast? ≠ some false) : Legal (v.map aux) := by
  constructor
  · rw [EndOK, List.getLast?_map]
    rcases h : v.getLast? with _|(_|_) <;> simp_all [aux]
  · rw [List.head?_map]
    simp [Option.map_eq_some_iff, aux]

theorem endOK_merge : (w.map merge).getLast? ≠ some false ↔ EndOK w := by
  simp [EndOK, Option.map_eq_some_iff]

theorem merge_head :
    (w.map merge).head? ≠ some true ↔ w.head?.getD X = X := by
  rw [List.head?_map]
  cases w.head? <;> simp

/-! ## Coefficients -/

open Finset

/-- Inverse pole (only for nonzero pole). -/
def r (a : Letter) (t : ℝ) : ℝ := if a = Y then 1 else t

def f (t : ℝ) : W → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | a :: w => fun n =>
      if a = X then f t w n / n
      else -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n

@[simp] theorem f_nil (t : ℝ) (n : ℕ) : f t [] n = if n = 0 then 1 else 0 := rfl

@[simp] theorem f_X (t : ℝ) (w : W) (n : ℕ) :
    f t (X :: w) n = f t w n / n := rfl

theorem f_cons {a : Letter} (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    f t (a :: w) n =
      -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n := by
  exact ite_eq_right ha

@[simp] theorem f_zero (t : ℝ) (w : W) : f t w 0 = if w = [] then 1 else 0 := by
  cases w <;> rw [f] <;> simp

theorem differentiable_f (w : W) (n : ℕ) :
    Differentiable ℝ (fun t => f t w n) := by
  induction w generalizing n with
  | nil => exact differentiable_const _
  | cons a w ih =>
    by_cases ha : a = X
    · subst a; exact (ih n).div_const _
    simp_rw [f_cons ha]
    refine .div_const (.neg (.fun_sum (fun m _ => .mul (.pow ?_ _) (ih m)))) _
    unfold r
    by_cases a = Y <;> simp [*]

/-! ## Bounds -/

variable {t : ℝ} {n : ℕ}

/-- A convenient majorant, the inverse square root shape being preserved by averaging. -/
def major (d n : ℕ) : ℝ := (4:ℝ)^d / Real.sqrt (n + 1)

theorem major_pos (d n : ℕ) : 0 < major d n := by unfold major; positivity

theorem major_succ (d n : ℕ) : major d n ≤ major (d+1) n := by
  unfold major; gcongr <;> simp

theorem summable_major (d : ℕ) : Summable (fun n => major d n / n) := by
  refine ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1:ℝ)/2 + 1 by norm_num)).mul_left ((4:ℝ)^d)).of_nonneg_of_le
      (fun n => div_nonneg (major_pos d n).le (by positivity)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; positivity
  unfold major
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_one_div,
    div_div]
  gcongr
  simp

open Real (sqrt) in
theorem avg_major (d n : ℕ) :
    (∑ m ∈ range n, major d m) / n ≤ major (d+1) n := by
  have hsum (k : ℕ) : (∑ m ∈ range k, major d m) ≤ (4:ℝ)^d * (2 * sqrt k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [major, div_eq_mul_inv, ← mul_add, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (major_pos (d+1) 0).le
  rw [div_le_iff₀ (by positivity)]
  apply (hsum n).trans
  rw [major, pow_succ, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem div_nat_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x / n ≤ x := by
  cases n with
  | zero => simpa
  | succ n => exact div_le_self hx (by simp)

private theorem avg_bound {g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m < n, |g m| ≤ major d m * c) :
    |-(∑ m ∈ range n, g m) / n| ≤ major (d+1) n * c := by
  rw [abs_div, abs_neg, Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (avg_major d n) hc)
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => h m (mem_range.mp hm))

theorem r_mem (ht : t ∈ Set.Icc 0 1) (a : Letter) :
    t ≤ r a t ∧ r a t ≤ 1 := by unfold r; split <;> simp [ht.2]

theorem abs_f_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n| ≤ major w.length n := by
  induction w generalizing n with
  | nil => cases n <;> simp [major]
  | cons a w ih =>
    by_cases h : a = X
    · subst a
      rw [f_X, abs_div, Nat.abs_cast]
      exact (div_nat_le (abs_nonneg _) n).trans ((ih n).trans (major_succ ..))
    rw [f_cons h, ← mul_one (major _ _)]
    refine avg_bound zero_le_one fun m _ => ?_
    obtain ⟨h₁,h₂⟩ := r_mem ht a
    rw [abs_mul, abs_pow, abs_of_nonneg (ht.1.trans h₁), mul_one]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (ht.1.trans h₁) h₂)) (ih _)

/-! ## Convergence -/

open Filter Topology

theorem tendsto_major (d : ℕ) : Tendsto (major d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

open Real (sqrt) in
private theorem major_backward (d m k : ℕ) :
    major d m ≤ major d (m+k) * (k+1) := by
  unfold major
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  nlinarith [show 0 ≤ (m:ℝ) * k^2 by positivity]

/-- A is a compact parameter interval bound, which can extend to 1 for
words not beginning with a nonzero pole letter. -/
def Usable (w : W) (A : ℝ) : Prop :=
  A ∈ Set.Ico (0:ℝ) 1 ∨ (A = 1 ∧ w.head?.getD X = X)

theorem Legal.bound (hw : Legal w) {A : ℝ} (hA : Usable w A) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 A, ∀ n, n * |f t w n| ≤ major w.length n * C := by
  have ha : A ≤ 1 := hA.elim (fun h => h.2.le) fun h => h.1.le
  cases w with
  | nil => exact ⟨0, fun t _ n => by cases n <;> simp⟩
  | cons x w =>
    cases x with
    | Y => exact False.elim (hw.first rfl)
    | X =>
      refine ⟨1, fun t ht n => ?_⟩
      rw [f_X, abs_div, Nat.abs_cast, mul_one]
      rcases n.eq_zero_or_pos with rfl|hn
      · simpa using (major_pos _ _).le
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)
    | Z i =>
      have ⟨ha₀,ha₁⟩ : A ∈ Set.Ico (0:ℝ) 1 := by
        simpa [Usable] using hA
      let g (k : ℕ) : ℝ := (k+1) * A^k
      have gs : Summable g := by
        have hz : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg ha₀]
        simpa [g, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
          (summable_geometric_of_norm_lt_one hz)
      refine ⟨∑' k, g k, fun t ht n => ?_⟩
      rw [f_cons (by simp), abs_div, abs_neg, Nat.abs_cast,
        show r (Z i) t = t from rfl]
      have s : (∑ m ∈ range n, g (n-m)) ≤ ∑' k, g k := by
        rw [← sum_image]
        · exact gs.sum_le_tsum _ (fun k _ => by unfold g; positivity)
        · intro k hk m hm h
          simp only [mem_coe, mem_range] at hk hm
          omega
      apply le_trans _ (mul_le_mul_of_nonneg_left s (major_pos ..).le)
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [mul_div_cancel₀ _ (by positivity), mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1, mul_comm]
      unfold g
      rw [← mul_assoc]
      have hmaj := major_backward (Z i :: w).length m (n-m)
      rw [Nat.add_sub_of_le (mem_range.mp hm).le] at hmaj
      exact mul_le_mul (((abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)).trans hmaj)
        (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 _) (le_trans (major_pos ..).le hmaj)

/-- Three-letter polylogarithm (for legal w and usable parameter t). -/
def G (w : W) (t : ℝ) : ℝ := ∑' n, f t w n

@[simp] theorem G_nil (t : ℝ) : G [] t = 1 := by simp [G]

variable {A : ℝ}

theorem Legal.majorized (hw : Legal w) (hA : Usable w A) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Set.Icc 0 A, ‖f t w n‖ ≤ u n := by
  obtain ⟨C, h⟩ := hw.bound hA
  refine ⟨fun n => if n = 0 then 1 else major w.length n / n * C, ?_, ?_⟩
  · refine (summable_congr_atTop ?_).mpr ((summable_major w.length).mul_right C)
    filter_upwards [eventually_ne_atTop 0] with n hn using ite_eq_right hn
  intro n t ht
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; split <;> simp
  dsimp only
  rw [ite_eq_right hn.ne', div_mul_eq_mul_div, le_div_iff₀' (by positivity), Real.norm_eq_abs]
  exact h t ht n

theorem Legal.summable (hw : Legal w) (ht : Usable w t) :
    Summable (f t w) := by
  obtain ⟨_, hu, h⟩ := hw.majorized ht
  have h0 : 0 ≤ t := ht.elim (fun x => x.1) (fun x => by simp [x.1])
  exact hu.of_norm_bounded (fun n => h n t ⟨h0, le_rfl⟩)

theorem Legal.uniform (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun k t => ∑ n ∈ range k, f t w n) (G w)
      atTop (Set.Icc 0 A) := by
  obtain ⟨_, hu, h⟩ := hw.majorized hA
  exact tendstoUniformlyOn_tsum_nat hu h

theorem Legal.decay (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun n t => n * f t w n) (fun _ => 0)
      atTop (Set.Icc 0 A) := by
  obtain ⟨C, h⟩ := hw.bound hA
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_major w.length).mul_const C).eventually
    (gt_mem_nhds (by simpa using hε))] with n hn t ht
  rw [dist_zero_left, norm_mul, Real.norm_natCast, Real.norm_eq_abs]
  exact (h t ht n).trans_lt hn

theorem Legal.continuousOn (hw : Legal w) (hA : Usable w A) :
    ContinuousOn (G w) (Set.Icc 0 A) := by
  refine (hw.uniform hA).continuousOn (Eventually.frequently
    (Eventually.of_forall fun k => Continuous.continuousOn ?_))
  exact continuous_finsetSum _ (fun n _ => (differentiable_f w n).continuous)

theorem Legal.at_zero (hw : Legal w) :
    Tendsto (G w) (𝓝[>] 0) (𝓝 (G w 0)) := by
  exact (hw.continuousOn (A := 1/2) (.inl (by constructor <;> norm_num))
    0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))

theorem Legal.at_one (hw : Legal w) (h : w.head?.getD X = X) :
    Tendsto (G w) (𝓝[<] 1) (𝓝 (G w 1)) := by
  exact (hw.continuousOn (.inr ⟨rfl, h⟩) 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)

/-! ## Merger at 1 -/

def merged (w : W) : W := (w.map merge).map aux

@[simp] theorem merged_nil : merged [] = [] := rfl

theorem merged_X (w : W) : merged (X :: w) = X :: merged w := rfl
theorem merged_cons (ha : a ≠ X) (w : W) :
    merged (a :: w) = Z 0 :: merged w := by cases a <;> first | rfl | contradiction

theorem Legal.merged (hw : Legal w) : Legal (merged w) :=
  legal_aux (endOK_merge.mpr hw.ok)

theorem f_diff_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * (1 - t^n) := by
  have h (k : ℕ) : 0 ≤ 1 - t^k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    by_cases ha : a = X
    · subst a
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      exact le_trans (div_nat_le (abs_nonneg _) n) <| (ih n).trans
        (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
    rw [merged_cons ha, f_cons ha, f_cons (by simp), ← sub_div, neg_sub_neg, ← neg_sub,
        ← sum_sub_distrib, show r (Z 0) t = t by rfl]
    refine avg_bound (h n) fun m hm => ?_
    have ⟨h₁,h₂⟩ := r_mem ht a
    calc
      _ ≤ |r a t ^ (n-m) * f t w m - t ^ (n-m) * f t w m| +
          |t ^ (n-m) * f t w m - t ^ (n-m) * f t (merged w) m| := abs_sub_le ..
      _ ≤ (1 - t ^ (n-m)) * major w.length m + t ^ (n-m) * (major w.length m * (1-t^m)) := by
        have hpow := pow_nonneg ht.1 (n-m)
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 h₁ _)), abs_of_nonneg hpow]
        gcongr
        · exact h _
        · exact pow_le_one₀ (ht.1.trans h₁) h₂
        · exact abs_f_le ht w m
        · exact ih m
      _ = _ := by
        have : t^(n-m) * t^m = t^n := by rw [← pow_add, Nat.sub_add_cancel hm.le]
        rw [← this]; ring

private theorem geom_aux (ht : t ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ n) :
    t^(n-m) * ((1-t^m)/m) ≤ (1-t^n)/n := by
  rcases m.eq_zero_or_pos with rfl|h
  · simp
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  have bound (k : ℕ) : 1 - t^k ≤ k*(1-t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      nlinarith [ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := k))]
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hm ih =>
    have hn := lt_of_lt_of_le h hm
    rw [Nat.succ_sub hm, pow_succ', mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih ht.1).trans
    rw [← mul_div_assoc, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [bound n, ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := n))]

theorem Safe.f_diff_le_div (hw : Safe w) (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * ((1 - t^n) / n) := by
  have h (m : ℕ) : 0 ≤ (1-t^m) / m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    cases a with
    | Y => exact False.elim hw
    | X =>
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      apply le_trans _ (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (f_diff_le ht w n) (by positivity)
    | Z i =>
      rw [merged_cons (by simp), f_cons (by simp), f_cons (by simp), ← sub_div,
          neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
      refine avg_bound (h n) fun m hm => ?_
      simp only [r, reduceCtorEq, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_pow, abs_of_nonneg ht.1]
      apply (mul_le_mul_of_nonneg_left (ih hw m) (pow_nonneg ht.1 _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (geom_aux ht hm.le) (major_pos ..).le

theorem f_one_merged (w : W) (n : ℕ) : f 1 (merged w) n = f 1 w n := by
  symm; simpa [sub_eq_zero] using f_diff_le (t := 1) ⟨zero_le_one, le_rfl⟩ w n

theorem Safe.merger (h : Safe w) (hw : Legal w) :
    Tendsto (fun t => G w t - G (merged w) t) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousOn (fun t => ∑' n, (f t w n - f t (merged w) n)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n => ((differentiable_f w n).continuous.sub
      (differentiable_f (merged w) n).continuous).continuousOn)
      (summable_major w.length) ?_
    intro n t ht
    exact (h.f_diff_le_div ht n).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (major_pos ..).le
        (sub_le_self _ (pow_nonneg ht.1 _))) (by positivity))
  have hlim := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  simp only [ContinuousWithinAt, f_one_merged, sub_self, tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact (hw.summable (.inl ht)).tsum_sub (hw.merged.summable (.inl ht))

theorem IsPure.f_invariant (hp : IsPure w) (t : ℝ) (n : ℕ) : f t w n = f 1 w n := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    have hp' : IsPure w := fun i hi => hp i (by simp [hi])
    cases a with
    | X => simp [ih hp']
    | Y => simp [f_cons, r, ih hp']
    | Z i => exact (hp i (by simp)).elim

theorem f_at_zero (hp : ¬ IsPure w) (n : ℕ) : f 0 w n = 0 := by
  unfold IsPure at hp
  obtain ⟨i,hi⟩ := not_forall_not.mp hp
  clear hp
  induction w generalizing n with
  | nil => simp at hi
  | cons a w ih =>
    cases a with
    | X => simp at hi; simp [ih _ hi]
    | Y => simp at hi; simp [f_cons, ih _ hi]
    | Z j =>
      rw [f_cons (by simp), sum_eq_zero]
      · simp
      · intro m hm
        have h := mem_range.mp hm
        simp [r, zero_pow (show n-m ≠ 0 by omega)]

theorem G_at_zero (hp : ¬ IsPure w) : G w 0 = 0 := by simp [G, f_at_zero hp]

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
