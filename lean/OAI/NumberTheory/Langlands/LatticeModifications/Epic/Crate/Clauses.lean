module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Pulling and meeting clauses

Coupon identities for maximum and chopped subtraction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate

open Combinatorics.Langlands

open Filter Mirror Depths
open scoped Ac

section Fees
variable {S J : Type*}

/-- Chopped subtraction of a constant fee. -/
def eraseFee (a : S → ℝ) (t : ℝ) : S → ℝ := fun s => max 0 (a s - t)

theorem eraseFee_le {a b : S → ℝ} {t : ℝ} :
    eraseFee a t ≤ b ↔ 0 ≤ b ∧ ∀ s, a s ≤ b s + t := by
  simp [Pi.le_def, eraseFee, forall_and]

theorem eraseFee_nn (a : S → ℝ) (t : ℝ) : 0 ≤ eraseFee a t := fun _ => le_max_left ..

/-- Maximum of a finite family and zero. -/
def maxFee (s : Finset J) (f : J → S → ℝ) : S → ℝ :=
  s.fold (· ⊔ ·) 0 f

@[simp] theorem maxFee_empty (f : J → S → ℝ) : maxFee ∅ f = 0 := by simp [maxFee]

theorem maxFee_insert [DecidableEq J] {s : Finset J} {j : J} (hj : j ∉ s)
    (f : J → S → ℝ) :
    maxFee (insert j s) f = f j ⊔ maxFee s f := Finset.fold_insert hj

theorem maxFee_apply_le (s : Finset J) (f : J → S → ℝ) (x) (b : ℝ) :
    maxFee s f x ≤ b ↔ 0 ≤ b ∧ ∀ j ∈ s, f j x ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [maxFee_insert hj, Pi.sup_apply, sup_le_iff, ih, Finset.forall_mem_insert]
    tauto

theorem le_maxFee_apply (s : Finset J) (f : J → S → ℝ) (x) (b : ℝ) :
    b ≤ maxFee s f x ↔ b ≤ 0 ∨ ∃ j ∈ s, b ≤ f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [maxFee_insert hj, Pi.sup_apply, le_sup_iff, ih, Finset.exists_mem_insert]
    tauto

theorem maxFee_le {s : Finset J} {f : J → S → ℝ} {b : S → ℝ} :
    maxFee s f ≤ b ↔ 0 ≤ b ∧ ∀ j ∈ s, f j ≤ b := by
  simp only [Pi.le_def, maxFee_apply_le, forall_and, Pi.zero_apply]
  grind

theorem maxFee_nn (s : Finset J) (f : J → S → ℝ) : 0 ≤ maxFee s f :=
  (maxFee_le.mp le_rfl).1

end Fees

variable {I : Type} {U : UFrame I} {g : I → Gear} {S : Type*} {X : ∀ i, (g i).N}
    {p : Crate U g S X} {E F : Plate g X} {a b : S → ℝ}

theorem Room.lower_fee (r : p.Room a) (hl : 0 ≤ b) (hu : b ≤ a) : p.Room b := by
  obtain ⟨_, t, ht, h⟩ := r
  exact ⟨hl, t, ht, fun _ => (hu _).trans (h _)⟩

theorem Room.erase_fee (r : p.Room a) {t : ℝ} (ht : 0 ≤ t) : p.Room (eraseFee a t) :=
  r.lower_fee (eraseFee_nn _ _) (eraseFee_le.mpr ⟨r.1, fun _ => le_add_of_nonneg_right ht⟩)

theorem Room.max_two (r : p.Room a) (s : p.Room b) : p.Room (a ⊔ b) := by
  refine ⟨r.1.trans le_sup_left, ?_⟩
  obtain ⟨t, ht, h⟩ := r.2
  obtain ⟨u, hu, k⟩ := s.2
  rcases le_total t u with e | e
  · exact ⟨u, hu, fun _ => max_le ((h _).trans e) (k _)⟩
  · exact ⟨t, ht, fun _ => max_le (h _) ((k _).trans e)⟩

theorem Pays.pull_erase (h : p.Pays a E) (hp : p.Healthy) (r : p.Room a)
    {t : ℝ} (ht : 0 ≤ t) : p.Pays (eraseFee a t) (p.pull t E) := by
  obtain ⟨v, hv, le⟩ := r.2
  intro n ε he
  obtain ⟨_, hd⟩ := hp.bound n
  filter_upwards [h n ε he, hd, hv.2] with i hi bd wi x hx
  have k := (p.stall i).width_pos.le
  apply le_trans _ (hi x hx)
  refine le_trans ?_ ((tau ((p.stall i).width * t) _).gap_pull _ _)
  refine gap_anti_right ?_ _
  rcases le_total t (a ((p.stall i).tag x)) with q | q
  · unfold Stall.bill Stall.slice
    have m : (p.stall i).width * eraseFee a t ((p.stall i).tag x) +
        (p.stall i).width * t = (p.stall i).width * a ((p.stall i).tag x) := by
      rw [← mul_add, eraseFee, max_eq_right (sub_nonneg.mpr q), sub_add_cancel]
    rw [← m]
    exact le_of_eq (pull_slice _ (mul_nonneg k (eraseFee_nn _ _ _)) (mul_nonneg k ht)
      (bd x hx).1 (m ▸ (mul_le_mul_of_nonneg_left (le _) k).trans wi))
  · simp [Stall.bill, Stall.slice, eraseFee, max_eq_left (sub_nonpos.mpr q)]

theorem Full.pull_erase (h : p.Full a E) (hp : p.Healthy) (r : p.Room a)
    {t : ℝ} (ht : 0 ≤ t) : p.Full (eraseFee a t) (p.pull t E) := by
  refine ⟨h.pays.pull_erase hp r ht, fun F H => (p.adjoint ..).mp (h.spans _ ?_)⟩
  exact (H.push (eraseFee_nn _ _) ht).anti (eraseFee_le.mp le_rfl).2

theorem Pays.max_inf (ha : p.Pays a E) (hb : p.Pays b F) :
    p.Pays (a ⊔ b) (E ⊓ F) := by
  intro n ε he
  filter_upwards [ha n ε he, hb n ε he] with i hi hj x hx
  rcases le_total (b ((p.stall i).tag x)) (a ((p.stall i).tag x)) with q | q
  · rw [Stall.bill, Pi.sup_apply, sup_eq_left.mpr q]
    exact (gap_mono_left inf_le_left _).trans (hi x hx)
  · rw [Stall.bill, Pi.sup_apply, sup_eq_right.mpr q]
    exact (gap_mono_left inf_le_right _).trans (hj x hx)

theorem Below.up_inf {T : Plate g X} (ha : p.Below T E) (hb : p.Below T F) :
    p.Below T (E ⊓ F) := by
  rw [below_iff] at ha hb ⊢
  intro ε he
  filter_upwards [ha _ (half_pos he), hb _ (half_pos he)] with i hi hj
  apply le_trans (div_le_div_of_nonneg_right
    (gap_inf₂_right (T i) (E i) (F i)) (p.cash_pos i).le)
  rw [add_div]
  exact (add_le_add hi hj).trans (by rw [add_halves])

theorem Full.max_inf (ha : p.Full a E) (hb : p.Full b F) :
    p.Full (a ⊔ b) (E ⊓ F) :=
  ⟨ha.pays.max_inf hb.pays, fun T h =>
    (ha.spans T (h.anti le_sup_left)).up_inf (hb.spans T (h.anti le_sup_right))⟩

theorem zero_top (p : Crate U g S X) : p.Full 0 ⊤ := by
  have : p.slice 0 = ⊤ := by funext i; simp [slice, Stall.slice]
  exact ⟨this ▸ p.pays_slice 0,
    fun _ _ => Below.of_eventually (Eventually.of_forall fun _ => le_top)⟩

variable {J : Type*}

theorem maxFee_full (s : Finset J) (f : J → S → ℝ) (u : J → Plate g X)
    (h : ∀ j ∈ s, p.Full (f j) (u j)) : p.Full (maxFee s f) (s.inf u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_top p
  | @insert j s hj ih =>
    rw [maxFee_insert hj, Finset.inf_insert]
    rw [Finset.forall_mem_insert] at h
    exact h.1.max_inf (ih h.2)

theorem maxFee_room (s : Finset J) (f : J → S → ℝ) (h : ∀ j ∈ s, p.Room (f j)) :
    p.Room (maxFee s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [maxFee_empty]
    exact ⟨le_rfl, 0, ⟨le_rfl, Eventually.of_forall fun i =>
      by rw [mul_zero]; exact (g i).c.pos.le⟩, fun _ => le_rfl⟩
  | @insert j s hj ih =>
    rw [maxFee_insert hj]
    rw [Finset.forall_mem_insert] at h
    exact h.1.max_two (ih h.2)

/-- Unmet fee cost; the gap of any full plates. -/
def penalty (p : Crate U g S X) (a b : S → ℝ) : ℝ :=
  p.value (a ⊔ b) - p.value a

theorem Full.penalty_limit (h : p.Full a E) (k : p.Full b F)
    (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) :
    p.Limit (fun i => Langlands.gap (E i) (F i)) (p.penalty a b) := by
  have w := h.gap (h.max_inf k) hp ha (ha.max_two hb) le_sup_left
  simpa only [Pi.inf_apply, Langlands.gap, ← inf_assoc, inf_idem, penalty] using w

theorem Full.below_iff (h : p.Full a E) (k : p.Full b F)
    (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) :
    p.Below E F ↔ p.penalty a b = 0 :=
  ⟨tendsto_nhds_unique (h.penalty_limit k hp ha hb),
    fun e => show p.Limit _ 0 from e ▸ h.penalty_limit k hp ha hb⟩

theorem penalty_zero_of_le (p : Crate U g S X) (l : b ≤ a) :
    p.penalty a b = 0 := by
  rw [penalty,sup_eq_left.mpr l,sub_self]

theorem penalty_swap {p : Crate U g S X} (a b : S → ℝ) :
    p.penalty a b = p.penalty b a + p.value b - p.value a := by
  rw [penalty,penalty,sup_comm,sub_add_cancel]

theorem penalty_sup_zero {d : S → ℝ} (hp : p.Healthy)
    (ha : p.Room a) (hb : p.Room b) (hd : p.Room d)
    (h1 : p.penalty a b = 0) (h2 : p.penalty a d = 0) :
    p.penalty a (b ⊔ d) = 0 := by
  obtain ⟨_,u,_⟩ := hp.exists_full ha
  obtain ⟨_,v,_⟩ := hp.exists_full hb
  obtain ⟨_,w,_⟩ := hp.exists_full hd
  apply (u.below_iff (v.max_inf w) hp ha (hb.max_two hd)).mp
  exact ((u.below_iff v hp ha hb).mpr h1).up_inf ((u.below_iff w hp ha hd).mpr h2)

theorem penalty_maxFee_zero {s : Finset J} {f : J → S → ℝ} (hp : p.Healthy)
    (ha : p.Room a) (hr : ∀ j ∈ s, p.Room (f j))
    (h : ∀ j ∈ s, p.penalty a (f j) = 0) :
    p.penalty a (maxFee s f) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [maxFee_empty]; exact penalty_zero_of_le p ha.1
  | @insert _ _ hj ih =>
    rw [Finset.forall_mem_insert] at hr h
    rw [maxFee_insert hj]
    exact penalty_sup_zero hp ha hr.1 (maxFee_room _ _ hr.2) h.1 (ih hr.2 h.2)

theorem penalty_nonneg (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) :
    0 ≤ p.penalty a b := by
  obtain ⟨_,u,_⟩ := hp.exists_full ha
  obtain ⟨_,v,_⟩ := hp.exists_full hb
  refine ge_of_tendsto (u.penalty_limit v hp ha hb) (Eventually.of_forall fun i => ?_)
  exact div_nonneg (gap_nonneg ..) (p.cash_pos i).le

theorem penalty_erase (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) {t} (ht : 0 ≤ t) :
    p.penalty (eraseFee a t) (eraseFee b t) ≤ p.penalty a b := by
  obtain ⟨_,u,_⟩ := hp.exists_full ha
  obtain ⟨_,v,_⟩ := hp.exists_full hb
  have z := (u.pull_erase hp ha ht).penalty_limit (v.pull_erase hp hb ht)
    hp (ha.erase_fee ht) (hb.erase_fee ht)
  refine le_of_tendsto_of_tendsto' z (u.penalty_limit v hp ha hb) fun i => ?_
  apply div_le_div_of_nonneg_right _ (p.cash_pos i).le
  exact (tau _ _).gap_pull _ _

theorem penalty_bite (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) {t} (ht : 0 ≤ t) :
    p.value b - p.value (eraseFee b t) ≤ p.value a - p.value (eraseFee a t) + p.penalty a b := by
  have h := penalty_erase hp hb ha ht
  rw [penalty_swap (eraseFee b t),penalty_swap b] at h
  linarith only [h,penalty_nonneg hp (ha.erase_fee ht) (hb.erase_fee ht)]

theorem penalty_triangle {d} (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) (hd : p.Room d) :
    p.penalty a d ≤ p.penalty a b + p.penalty b d := by
  obtain ⟨_,u,_⟩ := hp.exists_full ha
  obtain ⟨F,v,_⟩ := hp.exists_full hb
  obtain ⟨_,w,_⟩ := hp.exists_full hd
  refine le_of_tendsto_of_tendsto' (u.penalty_limit w hp ha hd)
    (Tendsto.add (u.penalty_limit v hp ha hb) (v.penalty_limit w hp hb hd)) fun i => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle _ (F i) _) (p.cash_pos i).le

theorem penalty_le_left {d} (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) (hd : p.Room d)
    (l : a ≤ b) :
    p.penalty b d ≤ p.penalty a d := by
  apply (penalty_triangle hp hb ha hd).trans
  rw [penalty_zero_of_le p l, zero_add]

theorem penalty_le_right {d} (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) (hd : p.Room d)
    (l : b ≤ d) :
    p.penalty a b ≤ p.penalty a d := by
  apply (penalty_triangle hp ha hd hb).trans
  rw [penalty_zero_of_le p l, add_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate
