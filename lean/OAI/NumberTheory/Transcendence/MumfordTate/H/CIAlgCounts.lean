module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgBlind

/-!
# Weight mismatch counts

For a normal-form system, use the weight-count bound for suffixes of
degrees 2,3,4. Weighted multiset counts admit a simple marked-letter
recurrence. A Cauchy bound already gives enough mismatching *ordered*
quadratic monomials, and we need a little following through of the
markings for sharp enough estimates.
-/

noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Blind.Counts

/-- Mismatch indicator. -/
def err (x y : ℂˣ) : ℤ := if x = y then 0 else 1

lemma pos (x y) : 0 ≤ err x y := by unfold err; split <;> decide

lemma join {x y} (h : x ≠ y) (z) : 1 ≤ err z x + err z y := by
  unfold err
  split_ifs with a b
  · exact (h (a.symm.trans b)).elim
  all_goals decide

variable {J : Type} [Fintype J] (w : J → ℂˣ)

def D := ∑ i, ∑ j, err (w i) (w j)

lemma corr {s : Finset ℂˣ} (x y : J → ℂˣ) (hx : ∀ i, x i ∈ s) :
    ∑ i, ∑ j, (1 - err (x i) (y j)) =
      ∑ z ∈ s, (∑ i, (1 - err (x i) z)) * ∑ j, (1 - err (y j) z) := by
  simp_rw [sum_mul, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (x i)]
  · simp [err, eq_comm]
  · intro z _ hz
    simp [err, Ne.symm hz]
  · simp [hx]

lemma cross (x y : J → ℂˣ) :
    D x + D y ≤ 2 * ∑ i, ∑ j, err (x i) (y j) := by
  let s := univ.image x ∪ univ.image y
  have hx (i) : x i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hy (i) : y i ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have h :
      2 * (∑ i, ∑ j, (1 - err (x i) (y j))) ≤
        (∑ i, ∑ j, (1 - err (x i) (x j))) + ∑ i, ∑ j, (1 - err (y i) (y j)) := by
    rw [corr _ _ hx, corr x x hx, corr y y hy, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun _ _ => by rw [← mul_assoc]; rw [← sq, ← sq]; exact two_mul_le_add_sq _ _
  simp only [sum_sub_distrib] at h
  unfold D
  linarith

variable (hw : ∃ j k, w j ≠ w k)
include hw

lemma singleton (t) :
    D w < 2 * Fintype.card J * ∑ j, err (w j) t := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ t := by
    by_contra! h
    obtain ⟨a,b,e⟩ := hw
    exact e ((h a).trans (h b).symm)
  have h (x y) : err x y ≤ err x t + err y t := by
    unfold err
    split_ifs <;> try decide
    rename_i h a b
    exact (h (a.trans b.symm)).elim
  calc
    D w < ∑ j, ∑ k, (err (w j) t + err (w k) t) :=
      sum_lt_sum (fun _ _ => sum_le_sum fun _ _ => h _ _)
        ⟨i,mem_univ _,sum_lt_sum (fun _ _ => h _ _) ⟨i,mem_univ _,by simp [err, hi]⟩⟩
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring

lemma lower : 2 * ((Fintype.card J : ℤ) - 1) ≤ D w := by
  obtain ⟨a,b,e⟩ := hw
  let x i := err (w a) (w i)
  let y i := 1 - x i
  have hx : 1 ≤ ∑ i, x i := (show 1 ≤ x b by simp [x, err, e]).trans
    (single_le_sum (fun _ _ => pos _ _) (mem_univ b))
  have hy : 1 ≤ ∑ i, y i := (show 1 ≤ y a by simp [y, x, err]).trans
    (single_le_sum (f := y) (fun _ _ => by unfold y x err; split <;> decide) (mem_univ a))
  have hc : (∑ i, x i) + ∑ i, y i = Fintype.card J := by
    simp [y, sum_sub_distrib]
  calc
    _ ≤ (∑ i, x i) * (∑ j, y j) + (∑ i, y i) * (∑ j, x j) := by
      rw [← hc]
      linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    _ ≤ D w := by
      simp_rw [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : w i = w j
      · unfold y x err; rw [h]; split_ifs <;> decide
      · unfold y x err; rw [ite_eq_right h]; split_ifs <;> decide

omit hw
variable [DecidableEq J]

def N (n) (t) := ∑ s : Sym J n, err (wt w s.val) t


def mark (n) (t) (i : J) :=
  ∑ s : Sym J n, (s.val.count i : ℤ) * err (wt w s.val) t

lemma mark_sum (n : ℕ) (t) : (n : ℤ) * N w n t = ∑ i, mark w n t i := by
  symm
  unfold mark
  rw [sum_comm, N, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul, ← Nat.cast_sum,
    Multiset.sum_count_eq_card (fun _ _ => mem_univ _), s.property]

lemma err_mul (x y t) : err (x * y) t = err y (t / x) := by
  simp only [err, eq_div_iff_mul_eq', mul_comm y]

lemma step (n) (t) (i) :
    mark w (n+1) t i = N w n (t / w i) + mark w n (t / w i) i := by
  unfold mark
  rw [← sum_subset (subset_univ (univ.image (Sym.cons i)))]
  · rw [sum_image (fun _ _ _ _ h => (Sym.cons_inj_right ..).mp h), N, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [show (Sym.cons i s).val = i ::ₘ s.val from rfl, wt_cons, err_mul,
      Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  · intro s _ h
    have hm : i ∉ s.val :=
      fun he => h (mem_image.mpr ⟨_,mem_univ _,Sym.cons_erase (s := s) he⟩)
    rw [Multiset.count_eq_zero.mpr hm, Nat.cast_zero, zero_mul]

lemma mark_one (t) (i) : mark w 1 t i = err (w i) t := by
  rw [step w 0, mark, N, Fintype.sum_unique, Fintype.sum_unique,
    Subsingleton.elim (default : Sym J 0) Sym.nil,
    show Sym.nil.val = (0 : Multiset J) from rfl, wt_zero, Multiset.count_zero,
    Nat.cast_zero, zero_mul, add_zero, ← err_mul, mul_one]

lemma one (t) : N w 1 t = ∑ i, err (w i) t := by
  simpa only [Nat.cast_one, one_mul, mark_one] using mark_sum w 1 t

/-- Diagonal correction. -/
def bonus (t) := ∑ i, err (w i * w i) t

lemma two (t) : D w + bonus w t ≤ 2 * N w 2 t := by
  let v i := t / w i
  have e : D v = D w := by simp [D, v, err]
  have h := cross w v
  rw [e, ← two_mul, mul_le_mul_iff_right₀ (by decide : (0:ℤ) < 2), sum_comm] at h
  have g := mark_sum w 2 t
  simp_rw [Nat.cast_ofNat, step w 1, one, mark_one] at g
  rw [g, sum_add_distrib]
  exact add_le_add h (sum_le_sum fun i _ => (err_mul ..).le)

omit [DecidableEq J] in
lemma bonus_pos (t) : 0 ≤ bonus w t := sum_nonneg fun _ _ => pos _ _

lemma sum_two (v : J → ℂˣ) : Fintype.card J * D w ≤ 2 * ∑ i : J, N w 2 (v i) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    (le_add_of_nonneg_right (bonus_pos w _)).trans (two w (v i))
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using h

include hw
variable [Nonempty J]

lemma mark_two (v : J → ℂˣ) : D w < 2 * ∑ i, mark w 2 (v i) i := by
  have hp : (0 : ℤ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hi (i) : D w < (2 * Fintype.card J) * mark w 2 (v i) i := by
    rw [step w 1, mark_one, one]
    exact (singleton w hw _).trans_le (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pos _ _)) (by positivity))
  have h := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hi i
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_comm 2,
    mul_assoc, mul_lt_mul_iff_right₀ hp] at h
  exact h

lemma three (t) :
    (Fintype.card J + 1) * D w < 6 * N w 3 t := by
  have g := mark_sum w 3 t
  simp_rw [Nat.cast_ofNat, step w 2, sum_add_distrib] at g
  let v i := t / w i
  linarith [sum_two w v, mark_two w hw v]

lemma four (hJ : (3 : ℤ) ≤ Fintype.card J) (t) :
    D w < N w 4 t := by
  have hD : 0 ≤ D w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos _ _
  have hi (i) : 2 * D w ≤ 3 * N w 3 (t / w i) := by
    linarith [three w hw (t / w i), mul_le_mul_of_nonneg_right hJ hD]
  have h := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  have g := mark_sum w 4 t
  simp_rw [Nat.cast_ofNat, step w 3, step w 2, sum_add_distrib] at g
  let v i := t / w i / w i
  linarith [sum_two w v, mark_two w hw v, mul_le_mul_of_nonneg_right hJ hD]


end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Blind.Counts

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Blind.Counts

variable {P : Format}

def col (t : P.I → ℂˣ) (d : ℕ) (j : P.I) :=
  if P.d j = d then ∑ i, err (t j) (t i) else 0

def loss (t : P.I → ℂˣ) (d : ℕ) := ∑ j, col t d j

variable (S : Normal P) (hc : S.Cancel)

lemma target_self {d} {r} (hr : ∀ i, (r i).card + d = P.d i)
    {j} (hj : P.d j = d) : S.target r j = S.u j := by
  have h := hr j
  have he : r j = 0 := Multiset.card_eq_zero.mp (by omega)
  simp [Normal.target, he]

include hc in
lemma total (d : ℕ) (r : P.I → Multiset P.J) (hr : ∀ i, (r i).card + d = P.d i) :
    ∑ i, N S.w d (S.target r i) ≤ D S.w + loss (S.target r) d := by
  have e : (Fintype.card (S.LossIdx d r) : ℤ) = loss (S.target r) d := by
    rw [Fintype.card_subtype, ← sum_boole, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : P.d j = d
    · simp [col, hj, target_self S hr hj, err]
    · simp [col, hj]

  have a : (Fintype.card (S.InIdx d r) : ℤ) = ∑ i, N S.w d (S.target r i) := by
    rw [Fintype.card_subtype, ← sum_boole, Fintype.sum_prod_type]
    simp [N, err]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all
  have b : (Fintype.card S.Off : ℤ) = D S.w := by
    rw [Fintype.card_subtype, ← sum_boole, Fintype.sum_prod_type]
    simp [D, err]
  rw [← e, ← a, ← b]
  exact_mod_cast S.bound d r hr hc

lemma sum_lt_omit (x : P.I → ℤ) {j} (hj : x j = 0)
    (h : ∀ i, x i ≤ 1) : ∑ i, x i ≤ (P.r : ℤ) - 1 := by
  have t := sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,by simp [hj]⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at t
  omega

lemma col_le (t : P.I → ℂˣ) (d) (j) :
    col t d j ≤ (P.r : ℤ) - 1 := by
  unfold col
  split
  · exact sum_lt_omit _ (j := j) (by simp [err]) (fun i => by unfold err; split <;> decide)
  · have := j.isLt
    omega

lemma loss_le (t : P.I → ℂˣ) (d) :
    loss t d ≤ P.r * ((P.r : ℤ) - 1) := by
  have h := sum_le_sum (s := univ) fun j _ => col_le t d j
  rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h

def bonusSum (t : P.I → ℂˣ) := ∑ i, bonus S.w (t i)

lemma bonus_low {t : P.I → ℂˣ} {i j} (h : t i ≠ t j) :
    (P.M : ℤ) ≤ bonusSum S t := by
  have a : (P.M : ℤ) ≤ bonus S.w (t i) + bonus S.w (t j) := by
    have g := sum_le_sum (s := univ) fun k _ => join h (S.w k * S.w k)
    rwa [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at g
  exact a.trans (add_le_sum (f := fun i => bonus S.w (t i))
    (fun _ _ => bonus_pos ..) (mem_univ _) (mem_univ _) (ne_of_apply_ne _ h))

include hc in
lemma quad (r : P.I → Multiset P.J) (hr : ∀ i, (r i).card + 2 = P.d i) :
    ((P.r : ℤ) - 2) * D S.w + bonusSum S (S.target r) ≤ 2 * loss (S.target r) 2 := by
  have h := sum_le_sum (s := univ) fun i _ => two S.w (S.target r i)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  unfold bonusSum
  linarith [total S hc 2 r hr]


def filler (d : ℕ) (i : P.I) := Multiset.replicate (P.d i - d) (0 : P.J)

lemma filler_len {d : ℕ} {i : P.I} (hi : d ≤ P.d i) :
    (filler d i).card + d = P.d i := by
  rw [filler, Multiset.card_replicate, Nat.sub_add_cancel hi]

variable (hm : 0 < P.m)

include hc hm in
lemma many (hr : 3 ≤ P.r) : False := by
  let t := S.target (filler 2)
  have hm' : P.r + 2 ≤ P.M := by unfold Format.M; omega
  have hD := lower S.w S.diff
  rw [Fintype.card_fin] at hD
  have hl : 2 * (((P.r : ℤ) - 2) * (P.r + 1)) + bonusSum S t ≤ 2 * loss t 2 := by
    apply le_trans _ (quad S hc (filler 2) fun i => filler_len (P.two_le i))
    rw [mul_left_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (by omega)) le_rfl
  by_cases h : ∃ i j, t i ≠ t j
  · obtain ⟨i,j,h⟩ := h
    have hm5 : (5 : ℤ) ≤ P.M := by omega
    linarith only [hl, hm5, bonus_low S h, loss_le t 2]
  · push Not at h
    have zero : loss t 2 = 0 := sum_eq_zero fun i _ => by
      unfold col
      split
      · exact sum_eq_zero fun j _ => by simp [err, h i j]
      · rfl
    have hb : 0 ≤ bonusSum S t := sum_nonneg fun _ _ => bonus_pos ..
    have hp : 0 < ((P.r : ℤ)-2) * (P.r+1) := mul_pos (by omega) (by omega)
    omega

variable (hP : ¬ P.Exceptional)
include hc hm hP

lemma pair (hr : P.r = 2) : False := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, P.d i = 2 from
    fun h => hP (.inl ⟨.inr hr,h⟩))
  have hi' : 3 ≤ P.d i := by have := P.two_le i; omega
  have : Nontrivial P.I := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin, hr]; decide)
  obtain ⟨j,hj⟩ := exists_ne i
  have eqx (k : P.J) :
      S.u i / (S.w k * wt S.w (filler 3 i)) = S.target (filler 2) j := by
    let r l := if l = i then k ::ₘ filler 3 i else filler 2 l
    have len (l) : (r l).card + 2 = P.d l := by
      unfold r
      split
      · subst l; rw [Multiset.card_cons, add_assoc]; exact filler_len hi'
      · exact filler_len (P.two_le l)
    let t := S.target r
    have hL := sum_lt_omit (col t 2) (j := i) (by simp [col, hi])
      (fun l => (col_le _ _ l).trans (by omega))
    have hB := quad S hc r len
    change ((P.r : ℤ) - 2) * D S.w + bonusSum S t ≤ 2 * loss t 2 at hB

    rw [show (P.r : ℤ)-2 = 0 by omega, zero_mul, zero_add] at hB
    have e : t i = t j := by
      by_contra he
      have := bonus_low S he
      unfold loss at hB
      unfold Format.M at this
      omega
    simpa [t, Normal.target, r, hj] using e
  obtain ⟨a,b,ne⟩ := S.diff
  exact ne (by simpa using (eqx a).trans (eqx b).symm)

lemma single (hr : P.r = 1) : False := by
  obtain ⟨i⟩ : Nonempty P.I := ⟨⟨0,by omega⟩⟩
  have hi (j : P.I) : j = i := by apply Fin.ext; omega
  have hN (d : ℕ) (hd : d ≤ P.d i) :
      N S.w d (S.target (filler d) i) ≤ D S.w := by
    have h := total S hc d (filler d)
      (fun j => filler_len (by rw [hi j]; exact hd))
    have g := loss_le (S.target (filler d)) d
    rw [sum_eq_single i (fun j _ he => (he (hi j)).elim) (by simp)] at h
    rw [show (P.r : ℤ)-1 = 0 by omega, mul_zero] at g
    omega
  have hM : (3 : ℤ) ≤ Fintype.card P.J := by
    rw [Fintype.card_fin]; unfold Format.M; omega
  by_cases h : 4 ≤ P.d i
  · exact (four S.w S.diff hM _).not_ge (hN _ h)

  have hd : P.d i = 3 := by
    have : P.d i ≠ 2 := fun eq => hP (.inl ⟨.inl hr, fun j => by rw [hi j, eq]⟩)
    have := P.two_le i
    omega
  have hm' : ¬ P.m ≤ 2 := fun h' => hP (.inr ⟨hr, fun j => by rw [hi j, hd], h'⟩)
  have hM' : (6 : ℤ) ≤ Fintype.card P.J + 1 := by
    rw [Fintype.card_fin]; unfold Format.M; omega
  have hD : 0 ≤ D S.w := by have := lower S.w S.diff; omega
  linarith only [mul_le_mul_of_nonneg_right hM' hD, hN _ hd.ge,
    three S.w S.diff (S.target (filler 3) i)]

public theorem impossible (hr : 0 < P.r) : False := by
  by_cases h : P.r = 1
  · exact single S hc hm hP h
  by_cases h' : P.r = 2
  · exact pair S hc hm hP h'
  exact many S hc hm (by omega)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Blind.Counts
