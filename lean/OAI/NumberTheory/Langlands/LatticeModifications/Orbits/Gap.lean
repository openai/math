module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Slopes
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic
import OAI.NumberTheory.Langlands.LatticeModifications.SlopeCalc
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Classify
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp

/-! # Positive gap bound -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

lemma Match.sum {I : Type} [Fintype I] {x y : I → ℚ} (h : Match x y)
    (g : ℚ → ℚ) : ∑ i, g (x i) = ∑ i, g (y i) := by
  obtain ⟨π,h⟩ := h
  simp_rw [h]
  exact Equiv.sum_comp π (fun i => g (y i))

variable [Fintype E] {q : Slopes n E}

@[expose] def mass (q : Slopes n E) : ℚ := ∑ e, ∑ i, max (q e i) 0

lemma Balanced.mass_pos (h : Balanced q) (hq : q ≠ 0) : 0 < mass q := by
  have ex : ∃ e i, 0 < q e i := by
    by_contra! g
    refine hq (funext fun e => funext fun i => ?_)
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => g e i)).mp
      (h e) i (Finset.mem_univ i)
  obtain ⟨e,i,hi⟩ := ex
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right ..)
    ⟨e, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => le_max_right ..)
    ⟨i, Finset.mem_univ _, hi.trans_le (le_max_left ..)⟩

lemma Balanced.mass_le_gap (h : Balanced q) : n * mass q ≤ gap q := by
  simp only [mass, Finset.mul_sum, gap]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun i _ => ?_
  rcases le_total (q e i) 0 with hi | hi
  · rw [max_eq_right hi, mul_zero]
    exact Finset.sum_nonneg fun _ _ => le_max_right ..
  · rw [max_eq_left hi]
    calc
      _ = ∑ j, (q e i - q e j) := by simp [Finset.sum_sub_distrib, h e]
      _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_left ..

lemma Balanced.mass_eq (h : Balanced q)
    (two : ∀ e i j, if 0 < q e i then q e j ≤ q e i else q e i ≤ q e j) :
    n * mass q = gap q := by
  simp only [mass, Finset.mul_sum, gap]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < q e i
  · have hj j : 0 ≤ q e i - q e j := sub_nonneg.mpr (by simpa [hi] using two e i j)
    rw [max_eq_left hi.le]
    simp [max_eq_left (hj _), Finset.sum_sub_distrib, h e]
  · have hj j : q e i - q e j ≤ 0 := sub_nonpos.mpr (by simpa [hi] using two e i j)
    rw [max_eq_right (not_lt.mp hi), mul_zero]
    simp [max_eq_right (hj _)]

lemma mass_slopes (σ : Equiv.Perm E) (M : Model n E) :
    mass (slopes σ M) = ∑ e, ∑ i, if 0 < slopes σ M e i then ((M e).weight i : ℚ) else 0 := by
  have h := (total σ M).sum_pos
  simp only [Fintype.sum_prod_type] at h
  exact h

lemma gap_congr {q' : Slopes n E} (h : ∀ e, Match (q e) (q' e)) : gap q = gap q' := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(h e).sum (fun x => ∑ j, max (x - q e j) 0)]
  exact Finset.sum_congr rfl fun i _ => (h e).sum (fun y => max (q' e i - y) 0)

@[simp] lemma gap_zero : gap (0 : Slopes n E) = 0 := by simp [gap]

variable {σ : Equiv.Perm E} [ZeroCast R p] [PerfectRing R p]
    {C : Gauge n E (Laurent p R)}

lemma HasSlopes.mass_integer (h : HasSlopes σ C q) : ∃ z : ℤ, mass q = ↑z := by
  obtain ⟨_,M,_,h⟩ := h
  have he : mass q = mass (slopes σ M) :=
    Finset.sum_congr rfl fun e _ => (h e).sum (fun x => max x 0)
  exact ⟨∑ e, ∑ i, if 0 < slopes σ M e i then (M e).weight i else 0, by
    rw [he, mass_slopes]; push_cast; rfl⟩

lemma HasSlopes.le_gap (h : HasSlopes σ C q) (hb : Balanced q) (hq : q ≠ 0) :
    (n : ℚ) ≤ gap q := by
  obtain ⟨z,hz⟩ := h.mass_integer
  have hp := hb.mass_pos hq
  rw [hz] at hp
  have hp' : 1 ≤ z := Int.add_one_le_of_lt (by exact_mod_cast hp)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg n)
    (by rw [hz]; exact_mod_cast hp')).trans hb.mass_le_gap

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end

/-! # Determinantal criterion for neutrality -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

variable [ZeroCast R p] [PerfectRing R p] [IsDomain R]

variable [Fintype E] {σ : Equiv.Perm E} {C : Gauge n E (Laurent p R)} {q : Slopes n E}

omit [IsDomain R] in
lemma HasSlopes.transport (h : HasSlopes σ C q) (e : E) : Match (q (σ e)) (q e) := by
  obtain ⟨_,M,_,h⟩ := h
  refine (h _).trans (Match.trans ?_ (h _).symm)
  exact ⟨_, fun i => by simpa [slopes] using ((total σ M).slope_perm (σ e,i)).symm⟩

lemma HasSlopes.sum (h : HasSlopes σ C q) (a : E → ℚ) (ha : ∀ e, a (σ e) = a e) :
    ∑ e, a e * ∑ i, q e i = ∑ e, a e * detOrd (C e) := by
  have ha' e : a (σ.symm e) = a e := by simpa using (ha (σ.symm e)).symm
  obtain ⟨H,M,h,hq⟩ := h
  have he e :
      detOrd (C e) = (∑ i, (M e).weight i) + detOrd (H e) - detOrd (H (σ.symm e)) := by
    have g := congrArg (fun X => detOrd (X e)) h
    simp only [Pi.mul_apply, F_apply, detOrd_mul, detOrd_frob, eval, detOrd_monomial] at g
    exact eq_sub_of_add_eq (g.trans (add_comm ..))
  have hc : ∑ e, a e * detOrd (H (σ.symm e)) = ∑ e, a e * detOrd (H e) := by
    simpa only [ha'] using Equiv.sum_comp σ.symm (fun e => a e * detOrd (H e))
  have hq' e : ∑ i, q e i = ∑ i, slopes σ M e i := (hq e).sum id
  simp only [he, Int.cast_sub, Int.cast_add, mul_sub, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hc, add_sub_cancel_right]
  simp only [Int.cast_sum, hq', Finset.mul_sum]
  have g := (total σ M).sum_slope_mul (fun x => a x.1) (by rintro ⟨e,i⟩; exact ha' e)
  simp only [Fintype.sum_prod_type] at g
  exact g

lemma HasSlopes.balanced_iff (h : HasSlopes σ C q) :
    Balanced q ↔ ∀ a : E → ℤ, (∀ e, a (σ e) = a e) → ∑ e, a e * detOrd (C e) = 0 := by
  let v e := ∑ i, q e i
  have hv e : v (σ e) = v e := (h.transport e).sum id
  constructor
  · intro hb a ha
    suffices he : ∑ e, (a e : ℚ) * detOrd (C e) = 0 by exact_mod_cast he
    rw [← h.sum (fun e => a e) (by simp [ha])]
    simp [hb _]
  intro hb e
  let a (d : E) : ℤ := if v d < 0 then -1 else 1
  have ha d : a (σ d) = a d := by simp [a, hv]
  have he : ∑ d, (a d : ℚ) * v d = 0 := by
    unfold v
    rw [h.sum (fun d => a d) (by simp [ha])]
    exact_mod_cast hb a ha
  have hp d : 0 ≤ (a d : ℚ) * v d := by
    by_cases g : v d < 0
    · simp [a, g, g.le]
    · simp [a, g, not_lt.mp g]
  have hn : (a e : ℚ) ≠ 0 := by unfold a; split <;> simp
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hp _)).mp he e
    (Finset.mem_univ _))).resolve_left hn

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end

/-! # Sharpness of the positive gap -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

variable {m : ℕ}

private def block (m : ℕ) : Weighted (Fin (m+1+1)) where
  perm :=
    { toFun := Fin.cases 0 fun i => (finRotate _ i).succ
      invFun := Fin.cases 0 fun i => ((finRotate _).symm i).succ
      left_inv := by intro i; cases i using Fin.cases <;> simp
      right_inv := by intro i; cases i using Fin.cases <;> simp }
  weight := Fin.cases 1 fun i => if i = Fin.last _ then -1 else 0

private lemma block_slope :
    (block m).slope = Fin.cases 1 (fun _ => -1 / (m+1)) := by
  apply Weighted.slope_eq _ _ (Fin.cases 0 (fun i => -(i.val : ℚ)/(m+1)))
  · intro i; cases i using Fin.cases <;> simp [block]
  intro i
  cases i using Fin.cases with
  | zero => simp [block]
  | succ i =>
    simp only [block, Fin.cases_succ, Equiv.coe_fn_mk]
    split
    · subst i
      rw [finRotate_last, Fin.val_zero, Fin.val_last]
      push_cast
      field_simp; ring
    · have hi : i.val < m := by grind
      rw [finRotate_of_lt hi]
      simp only
      push_cast; ring

private lemma slope_unit (i : Fin n) : (1 : Weighted (Fin n)).slope i = 0 := by
  simp [Weighted.slope, Weighted.cost]

variable (σ : Equiv.Perm E) [Fintype E] [Nonempty E]

set_option backward.isDefEq.respectTransparency.types false in
private lemma sharp_model (m : ℕ) : ∃ M : Model (m+1+1) E,
    Balanced (slopes σ M) ∧ slopes σ M ≠ 0 ∧ gap (slopes σ M) = (m+1+1 : ℕ) := by
  classical
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨r,r₀⟩ := Roots.exists_root σ e₀
  let P : Model (m+1+1) E := fun e => if e=e₀ then block m else 1
  let M := extend r P
  let q := slopes σ M
  let f : ℚ := period σ e₀
  let b : ℚ := -1 / (m+1)
  have hf : 0 < f := by unfold f; exact_mod_cast Roots.period_pos σ e₀
  have hb : b < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have on {e} (he : r.root e = e₀) :
      q e = Fin.cases (1/f) (fun _ => b/f) := by
    funext i
    dsimp only [q,M]
    rw [extend_slopes, he]
    cases i using Fin.cases <;> simp [P, block_slope, b, f]
  have off {e} (he : r.root e ≠ e₀) : q e = 0 := by
    funext i
    dsimp only [q,M]
    rw [extend_slopes]
    simp [P, he, slope_unit]
  have hp : 0 < 1/f := by positivity
  have hn : b/f ≤ 0 := (div_neg_of_neg_of_pos hb hf).le
  have bal : Balanced q := by
    intro e
    by_cases he : r.root e = e₀
    · rw [on he, Fin.sum_univ_succ]
      simp [b]
      field_simp
      ring
    · simp [off he]
  refine ⟨M, bal, fun h => ?_, ?_⟩
  · change q = 0 at h
    have g := congrFun (congrFun h e₀) 0
    rw [on r₀] at g
    exact hp.ne' g
  have mass_one : mass q = 1 := by
    have hM : M e₀ = block m := by simp [M, extend, r.pos_eq_zero, r₀, P]
    rw [mass_slopes σ M]
    change ∑ e, ∑ i, (if 0 < q e i then _ else _) = _
    rw [Fintype.sum_eq_single e₀]
    · rw [on r₀, hM, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, ite_eq_left hp, ite_eq_right (not_lt.mpr hn)]
      simp [block]
    · intro e he
      have : M e = 1 := by
        dsimp only [M, extend]
        split
        · simp [P, (r.pos_eq_zero e).mp ‹_›, he]
        · rfl
      simp [this]
  change gap q = _
  rw [← bal.mass_eq, mass_one, mul_one]
  intro e i j
  by_cases he : r.root e = e₀
  · rw [on he]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ, ite_eq_left hp, ite_eq_right (not_lt.mpr hn)] <;>
      first | exact le_rfl | exact hn.trans hp.le
  · simp [off he]

variable (p R) in
lemma sharp [ZeroCast R p] [PerfectRing R p] (hn : 2 ≤ n) :
    ∃ (C : Gauge n E (Laurent p R)), ∃ q,
      HasSlopes σ C q ∧ Balanced q ∧ q ≠ 0 ∧ gap q = n := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2, by omega⟩
  obtain ⟨M,h⟩ := sharp_model σ m
  have hM : Normal σ (eval p R M) 1 M := by simp [Normal]
  exact ⟨_, _, hM.hasSlopes, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

end
end
