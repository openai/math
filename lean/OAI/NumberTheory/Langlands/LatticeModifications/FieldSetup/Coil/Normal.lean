module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Approx
import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil

/-!
# Normalized coil lemma

The kernel of reduction is contracting under Frobenius in a
double-filtration sense. This forces uniqueness. Actual tags
agree through positive depth so existence is by direct iteration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

open ArithmeticGeometry.Langlands

open Digit _root_.OAI.NumberTheory.Langlands.Witt Filter

variable {p : Nat.Primes} {x y z : (FrameC p)ˣ} {d : ℝ}
local notation "R" => FrameC p
local notation "K" => Tilt p (Cp p)
local notation "P" => (p.val : ℝ)

private lemma deep (p : Nat.Primes) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (p.val : ℝ) ^ n * d) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast p.property.one_lt)).atTop_mul_const hd

lemma zero_fixed (x : R) (hf : Frame.frob x = x)
    (hr : Frame.red p K x = 0) : x = 0 := by
  apply Frame.zero_of_fil
  intro s i
  obtain ⟨d,hd,h⟩ := Frame.fil_small_of_red (x := x) (i := i)
    (by rw [hr]; exact Laurent.zero_fil _)
  have H (n : ℕ) : x ∈ Frame.fil p K (P ^ n * d) i := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← hf]
      exact Frame.frob_mem_fil ih
  obtain ⟨n,hn⟩ := (deep p hd).eventually (eventually_ge_atTop s) |>.exists
  exact Frame.fil_anti hn le_rfl (H n)

lemma Normal.unique (hx : Normal z x) (hy : Normal z y) : x = y := by
  have h : ft p 1 (x/y) = x/y := by
    rw [map_div]
    exact (mul_div_mul_right_eq_div _ _ ((pTag p).z / z)).symm.trans (by rw [← hx.lang, ← hy.lang])
  apply div_eq_one.mp
  apply Units.ext
  apply sub_eq_zero.mp
  apply zero_fixed
  · rw [map_sub, Units.val_one, map_one, ← turn_one, ← ft_val, h]
  · rw [map_sub, Units.val_one, map_one, sub_eq_zero]
    have := congrArg (fun a : Rˣ => Frame.red p K a.val) (div_mul_cancel x y)

    rwa [Units.val_mul, map_mul, hx.red, hy.red, mul_one] at this

def factor (z : Rˣ) := (pTag p).z / z

def tally (z : Rˣ) : ℕ → Rˣ
  | 0 => 1
  | n+1 => ft p 1 (tally z n) * factor z

def Mist (z : Rˣ) (d : ℝ) : Prop := z.val - p.val ∈ Fr.ideal p d

lemma mist_iff : Mist z d ↔ near d z (pTag p).z := by
  rw [Mist, near_iff, pTag_val]

lemma Mist.factor (h : Mist z d) : near d (factor z) 1 :=
  div_self' z ▸ (near _).div ((near _).symm (mist_iff.mp h)) ((near _).refl z)

lemma Mist.tally (h : Mist z d) (hd : 0 < d) (n : ℕ) :
    near d (tally z n) 1 := by
  induction n with
  | zero => exact (near _).refl _
  | succ n ih =>
    have f := near_ft_one_iff.mpr ih
    rw [map_one] at f
    have g := near_mono (d := d) f
      (le_mul_of_one_le_left hd.le (by exact_mod_cast p.property.one_le))
    simpa [Coil.tally] using (near _).mul g h.factor

lemma tally_cauchy (h : Mist z d) (hd : 0 < d) {n m : ℕ} (hm : n ≤ m) :
    near (P ^ n * d) (tally z m) (tally z n) := by
  induction n generalizing m with
  | zero => simpa [Coil.tally] using h.tally hd m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ', mul_assoc, tally, tally]
      exact (near _).mul (near_ft_one_iff.mpr (ih (Nat.le_of_succ_le_succ hm))) ((near _).refl _)

lemma tally_limit (h : Mist z d) (hd : 0 < d) :
    ∃ x : Rˣ, Normal z x ∧ ∀ n, near (P ^ n * d) x (tally z n) := by
  obtain ⟨x,hx⟩ := near_complete (tally z) (by
    intro t
    obtain ⟨n,hn⟩ := ((deep p hd).eventually (eventually_ge_atTop t)).exists
    exact ⟨n, fun _ _ ha hb =>
      near_mono ((near _).trans (tally_cauchy h hd ha)
        ((near _).symm (tally_cauchy h hd hb))) hn⟩)
  have H (n) : near (P ^ n * d) x (tally z n) := by
    obtain ⟨m,hm,h'⟩ := ((eventually_ge_atTop n).and (hx _)).exists
    exact (near _).trans h' (tally_cauchy h hd hm)
  refine ⟨x, ⟨near_sep ?_, ?_⟩, H⟩
  · intro t
    obtain ⟨m,hm,hm'⟩ := ((deep p hd).eventually (eventually_ge_atTop t)
      |>.and (eventually_ge_atTop 1)).exists
    cases m with
    | zero => omega
    | succ n =>
      refine near_mono ((near _).trans (H (n+1)) ?_) hm
      rw [tally, pow_succ', mul_assoc]
      exact (near _).mul (near_ft_one_iff.mpr ((near _).symm (H n))) ((near _).refl _)
  · simpa [tally] using near_red (H 0) (by simpa)

lemma tail_normal (h : Mist z d) (hd : 0 < d) :
    Normal z (tail z) := by
  obtain ⟨x,hx,-⟩ := tally_limit h hd
  rw [tail, dite_eq_left (show ∃ x, Normal z x from ⟨x,hx⟩)]
  exact Classical.choose_spec _

lemma tail_tally (h : Mist z d) (hd : 0 < d) (n : ℕ) :
    near (P ^ n * d) (tail z) (tally z n) := by
  obtain ⟨x,hx,h'⟩ := tally_limit h hd
  rw [(tail_normal h hd).unique hx]
  exact h' n

lemma tail_near (h : Mist z d) (hd : 0 < d) :
    near d (tail z) 1 := by simpa [tally] using tail_tally h hd 0

lemma mist_tag (t : StringTag p) :
    ∃ d > 0, Mist t.z d := by
  obtain ⟨d,hd,h⟩ := t.deep
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at h
  exact ⟨d,hd,h⟩

lemma normal_tag (t : StringTag p) :
    Normal t.z (tail t.z) := by
  obtain ⟨_,hd,h⟩ := mist_tag t
  exact tail_normal h hd

lemma tail_pTag : tail (pTag p).z = 1 :=
  (normal_tag _).unique ⟨by simp, by simp⟩

lemma load_zero : load z 0 = tail z := by rw [load, zpow_zero, one_mul, ft_zero]

lemma load_turn (z : Rˣ) (k n : ℤ) :
    load z (k+n) = (pTag p).z ^ k * ft p k (load z n) := by
  rw [load, load, ft_add, zpow_add, map_mul, map_zpow, ft_pTag, mul_assoc]

lemma load_add_one (h : Normal z (tail z)) (n : ℤ) :
    load z (n+1) = load z n * ft p n z := by
  have he : load z 1 = tail z * z := by
    rw [h.lang]
    unfold load
    rw [mul_assoc, div_mul_cancel, zpow_one, mul_comm]
  rw [load_turn, he, map_mul, ← mul_assoc]
  rfl

lemma load_near (h : Mist z d) (hd : 0 < d) (n : ℤ) :
    near (P ^ n * d) (load z n) ((pTag p).z ^ n) := by
  have H := (near_ft_iff n).mpr (tail_near h hd)
  rw [map_one] at H
  simpa [load] using (near _).mul ((near _).refl ((pTag p).z ^ n)) H

lemma mist_beta : Mist (beta p).z (logP p) := by
  rw [Mist, Tag.z_val, beta, Tag.standard_α, map_sub, map_natCast,
    sub_right_comm, sub_self, zero_sub, neg_mem_iff, Fr.ideal,
    Frame.algebraMap_mem_ideal, div_self (logP_pos p).ne', teichmuller_mem_bracket]
  rw [Deep, Tilt.norm_pFlat, pRad, Real.rpow_neg_one]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
