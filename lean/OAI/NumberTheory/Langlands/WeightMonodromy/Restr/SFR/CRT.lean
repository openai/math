module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Increment
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
Two-part CRT suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A : Type} [Fintype A] {C : Ac} [Abel C]
  (X : ℝ → C) (f : ∀ H K, (Option A → ℝ) → Mor (X H) (X K))

def TwoCRT : Prop :=
  ∀ ⦃H x y⦄, Increment H (width y) x → Increment H (width x) y → x ⊓ y = 0 →
    (f H (width y) x).ker ⊓ (f H (width x) y).ker = ⊥

variable [Measured C] {X f}

private theorem detect_crt (a : Action X f) (two : TwoCRT X f)
    (z : len C (X 0) = 0)
    {ι : Type} (x : ι → Option A → ℝ) (hx : 0 ≤ x)
    (dj : Pairwise fun i j => x i ⊓ x j = 0)
    (t : Finset ι) {H} (h : H = width (∑ i ∈ t, x i))
    (v : El (X H))
    (hv : ∀ i ∈ t, f H (width (x i)) ((∑ j ∈ t, x j) - x i) v = 0) :
    v = 0 := by
  classical
  induction t using Finset.induction_on generalizing H with
  | empty =>
    rw [Finset.sum_empty, width_zero] at h
    subst H
    have zz : aid (X 0) = 0 := Measured.faithful.eq_zero.mp z
    rw [← Mor.aid_apply v, zz, Mor.zero_apply]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi] at h hv
    let y := ∑ j ∈ t, x j
    have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ => hx _
    have inc : Increment H (width y) (x i) :=
      ⟨hx i, width_nonneg hy, by rw [h,width_add]; exact add_comm ..⟩
    have inc' : Increment H (width (x i)) y :=
      ⟨hy, width_nonneg (hx i), by rw [h,width_add]⟩
    have d : x i ⊓ y = 0 := by
      funext p
      change min (x i p) (y p) = 0
      rcases (hx i p : 0 ≤ x i p).eq_or_lt with eq|lt
      · rw [← eq]; exact min_eq_left (hy p)
      have e : y p = 0 := by
        unfold y
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have ne : i ≠ j := by rintro rfl; contradiction
        have m : min (x i p) (x j p) = 0 := congrFun (dj ne) p
        rcases min_choice (x i p) (x j p) with l|r
        · exact (lt.ne' (l.symm.trans m)).elim
        · exact r.symm.trans m
      rw [e]; exact min_eq_right lt.le
    suffices v ∈ (⊥ : Sb (X H)) from this
    rw [← two inc inc' d]
    constructor
    · change (f _ _ _ v) = 0
      apply ih rfl
      intro j hj
      have le : x j ≤ y := Finset.single_le_sum (fun k _ => hx k) hj
      have ij : Increment (width y) (width (x j)) (y - x j) :=
        ⟨sub_nonneg.mpr le, width_nonneg (hx j), by rw [width_sub, add_sub_cancel]⟩
      rw [← Mor.seq_apply, a.trans inc ij, ← add_sub_assoc]
      exact hv j (Finset.mem_insert_of_mem hj)
    · have m := hv i (Finset.mem_insert_self ..)
      rw [add_sub_cancel_left] at m
      exact m

theorem Action.crt (a : Action X f) (two : TwoCRT X f) (r : ℝ)
    (len_eq : ∀ {H}, 0 ≤ H → len C (X H) = H*r) :
    CRT X f := by
  intro ι _ x hx dj
  have hw (i) : 0 ≤ width (x i) := width_nonneg (hx i)
  have z : len C (X 0) = 0 := by rw [len_eq le_rfl, zero_mul]
  let g := fun i => f (∑ j, width (x j)) (width (x i)) ((∑ j, x j) - x i)
  have m : (bipro.lift g).Monic := by
    refine Mor.monic_iff.mpr fun v hv => detect_crt a two z x hx dj Finset.univ ?_ v ?_
    · simp only [width, Finset.sum_apply]
      rw [Finset.sum_comm]
    · rw [bipro.lift_apply, bipro.tuple_eq_zero] at hv
      exact fun i _ => hv i
  refine m.isIso (Measured.faithful.epic_of_rk ?_)
  refine ((len C).rk_monic m).trans (show len C _ = len C _ from ?_)
  rw [len_eq (Finset.sum_nonneg fun i _ => hw i), Length.apply_bipro]
  simp only [fun i => len_eq (hw i), Finset.sum_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
