module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Reader
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Filling a tile

Given a set W well-packed at the coarse scale, choose a representative
in each coarse cell so the represented points are covered by a small
number of translates of W-W at the fine scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Finset Digit
open scoped Pointwise

lemma injOn_floor (S : Set ℝ) (N : ℝ) (hN : 0 < N)
    (h : S.Pairwise (fun a b => 1 ≤ N * |a-b|)) :
    Set.InjOn (fun x => ⌊N*x⌋) S := by
  intro x hx y hy hxy
  by_contra ne
  specialize h hx hy ne
  have fx := Int.floor_eq_iff.mp (rfl : ⌊N*x⌋ = _)
  have fy := Int.floor_eq_iff.mp hxy.symm
  rw [← abs_of_pos hN, ← abs_mul] at h
  exact h.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)



lemma floor_carry (a b : ℝ) :
    ⌊a+b⌋ - ⌊a⌋ - ⌊b⌋ ∈ Icc (0:ℤ) 1 := by
  have fa := Int.floor_eq_iff.mp (rfl : ⌊a⌋ = _)
  have fb := Int.floor_eq_iff.mp (rfl : ⌊b⌋ = _)
  have fc := Int.floor_eq_iff.mp (rfl : ⌊a+b⌋ = _)
  have : -1 < ⌊a+b⌋ - ⌊a⌋ - ⌊b⌋ ∧ ⌊a+b⌋ - ⌊a⌋ - ⌊b⌋ < 2 := by
    constructor <;> apply (Int.cast_lt (R := ℝ)).mp <;> push_cast <;> linarith
  exact mem_Icc.mpr (by omega)

private lemma cover (c : ℕ) (W : Finset ℝ) (hne : W.Nonempty)
    (hw : ∀ x ∈ W, |x| ≤ 1)
    (hs : (W : Set ℝ).Pairwise (fun a b => 1 ≤ N c * |a-b|)) :
    ∃ T : Finset ℤ, #T * (#W:ℝ) ≤ 6 * N c ∧
    ∀ x : Digit c, ∃ w ∈ W - W, (x.val:ℤ) - ⌊N c * w⌋ ∈ T := by
  let m : ℤ := 2 ^ c
  have hm : 0 < m := pow_pos (by decide) _
  have hcm : N c = m := by simp [N,m]
  let A := Ico 0 m
  let B := W.image fun x => ⌊N c * x⌋
  have hc : #B = #W := card_image_iff.mpr (injOn_floor _ _ (N_pos c) hs)
  have hAB : A + B ⊆ Ico (-m) (m+m) := by
    intro k hk

    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨ha0,ha1⟩ := mem_Ico.mp ha
    have hb : |N c * x| ≤ m := by
      rw [abs_mul, abs_of_pos (N_pos _), ← hcm]
      simpa using mul_le_mul_of_nonneg_left (hw x hx) (N_pos c).le
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    have hl' : -m ≤ ⌊N c * x⌋ := Int.le_floor.mpr (by simpa using hl)
    have hr' : ⌊N c * x⌋ ≤ m := by exact_mod_cast (Int.floor_le _).trans hr
    exact mem_Ico.mpr ⟨hl'.trans (le_add_of_nonneg_left ha0), add_lt_add_of_lt_of_le ha1 hr'⟩
  have hW : (0:ℝ) < #W := by exact_mod_cast hne.card_pos
  obtain ⟨F, -, hF, h⟩ := ruzsa_covering_add (A := A) (B := B)
    (K := 3 * N c / #W) (hne.image _) (by
      rw [hc, div_mul_cancel₀ _ hW.ne', hcm]
      have hcard := card_le_card hAB
      rw [Int.card_Ico, show m+m - -m = 3*m by ring] at hcard
      exact_mod_cast (show (#(A+B) : ℤ) ≤ 3*m by omega))
  refine ⟨F + Icc 0 1, ?_, ?_⟩
  · have hl : (#(F + Icc 0 1) : ℝ) ≤ #F * 2 := by
      exact_mod_cast card_add_le (s := F) (t := Icc 0 1)
    apply (mul_le_mul_of_nonneg_right hl hW.le).trans
    linarith [(le_div_iff₀ hW).mp hF]

  · intro x
    have hx : (x.val:ℤ) ∈ A :=
      mem_Ico.mpr ⟨by positivity, by unfold m; exact_mod_cast ZMod.val_lt x⟩
    obtain ⟨a,ha,b,hb,hab⟩ := mem_add.mp (h hx)
    obtain ⟨b₁,hb₁,b₂,hb₂,rfl⟩ := mem_sub.mp hb
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hb₁
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb₂
    refine ⟨w-v, sub_mem_sub hw' hv, mem_add.mpr
      ⟨a,ha,_,floor_carry (N c * (w-v)) (N c * v),?_⟩⟩
    rw [← mul_add, sub_add_cancel, ← hab]
    ring


structure Filled {c f : ℕ} (S : Tile c f) (W : Finset ℝ) where
  point : Digit c → ℝ
  mem : ∀ x, point x ∈ W-W
  shifts : Finset ℤ
  cost : #shifts * (#W:ℝ) ≤ 6 * N c
  near : ∀ x, ⌊N (c+f) * (point x - Cell.val (x, S.rep x))⌋ ∈ shifts

theorem fill_exists (c f : ℕ) (W : Finset ℝ) (hne : W.Nonempty)
    (hw : ∀ x ∈ W, |x| ≤ 1)
    (hs : (W : Set ℝ).Pairwise (fun a b => 1 ≤ N c * |a-b|)) :
    ∃ S : Tile c f, Nonempty (Filled S W) := by
  obtain ⟨T,hT,h⟩ := cover c W hne hw hs
  choose point hm hk using h
  let S : Tile c f := ⟨fun x => Digit.floor f (N c * point x)⟩
  let shift (k : ℤ) := -(2^f * k)
  refine ⟨S, ⟨point, hm, T.image shift, ?_, ?_⟩⟩
  · apply le_trans _ hT
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast card_image_le
  · intro x
    let z := N c * point x
    let k := (x.val:ℤ) - ⌊z⌋
    let err := Int.fract (N f * z)
    refine mem_image.mpr ⟨k,hk x,?_⟩
    have hrep : (S.rep x).toReal = z - ⌊z⌋ - err / N f := toReal_floor _

    have hval : N (c+f) * (point x - Cell.val (x,S.rep x)) = (shift k : ℝ) + err := by
      rw [N_add, mul_comm (N c), mul_assoc, mul_sub, Cell.val_def, mul_add, N_mul_toReal,
        mul_div_cancel₀ _ (N_pos _).ne', hrep]
      change N f * (z - _) = _
      unfold shift k
      push_cast
      rw [← show N f = 2^f from rfl]
      field_simp [(N_pos f).ne']
      ring
    rw [hval, Int.floor_intCast_add, Int.floor_fract, add_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
