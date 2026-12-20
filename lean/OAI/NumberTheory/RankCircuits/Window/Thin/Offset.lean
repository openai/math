module

public import OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
public import OAI.NumberTheory.RankCircuits.Window.Thin.Behrend

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter Real
open scoped Topology


namespace Thin

abbrev Pattern := Set.Icc (1:ℤ) 8 × Set.Icc (-20:ℤ) 20 × ZMod 30

def offset (f : Pattern) (x : ℝ) : ℤ :=
  f.1.val * ⌊x⌋ + if (⌊x⌋ : ZMod 30) = f.2.2 then f.2.1.val else 0

def hash (p : ℕ) (f : Pattern) (x : ℝ) : ZMod p := offset f x

private lemma small_zero {e : ℤ} {p : ℕ} (h : (e : ZMod p) = 0)
    (hs : |e| < (p:ℤ)) : e = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rcases abs_cases e with ⟨he,he'⟩|⟨he,he'⟩ <;> rw [he] at hs
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt he' hs h
  · exact neg_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hs (by simpa))

private lemma offset_close (f : Pattern) (x : ℝ) :
    |(offset f x:ℝ) - f.1.val * x| ≤ 28 := by
  have hc : (f.1.val:ℝ) ∈ Set.Icc (1:ℝ) 8 :=
    ⟨by exact_mod_cast f.1.property.1, by exact_mod_cast f.1.property.2⟩
  have hc0 := zero_le_one.trans hc.1
  have he₁ : (-20:ℝ) ≤ f.2.1.val := by exact_mod_cast f.2.1.property.1
  have he₂ : (f.2.1.val:ℝ) ≤ 20 := by exact_mod_cast f.2.1.property.2
  rw [offset, abs_le]
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le x) hc0
  have h₂ := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one x).le hc0
  split <;> push_cast <;> constructor <;> linarith [hc.2]

lemma hash_ne {p : ℕ} {U x y : ℝ} (hp : 8*U + 56 < p) (f : Pattern)
    (hx : x ∈ Set.Icc 0 U) (hy : y ∈ Set.Icc 0 U) (hd : 100 < |x-y|) :
    hash p f x ≠ hash p f y := by
  intro h
  have hc : (1:ℝ) ≤ f.1.val := by exact_mod_cast f.1.property.1
  have hc' : (f.1.val:ℝ) ≤ 8 := by exact_mod_cast f.1.property.2
  have he : offset f x = offset f y := by
    rw [← sub_eq_zero]
    apply small_zero (p := p)
    · rw [Int.cast_sub]
      exact sub_eq_zero.mpr h
    · have hxy : |f.1.val * (x-y)| ≤ 8*U := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hc)]
        gcongr
        rw [abs_le]; constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
      have : |(offset f x:ℝ) - offset f y| < p := by
        rw [abs_lt]
        constructor <;> linarith only [abs_le.mp hxy, hp,
          abs_le.mp (offset_close f x), abs_le.mp (offset_close f y)]
      exact_mod_cast this
  have hx' := offset_close f x
  rw [he] at hx'
  have : |f.1.val * (x-y)| ≤ 56 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx', abs_le.mp (offset_close f y)]
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hc)] at this
  linarith only [this, hd, le_mul_of_one_le_left (abs_nonneg (x-y)) hc]

private lemma exists_offset {x y z : ℝ} {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 8)
    (h : |a*x + b*y - ((a:ℝ)+b)*z| ≤ 10) :
    ∃ f, a * offset f x + b * offset f y = (a+b) * offset f z := by
  let e := a*⌊x⌋ + b*⌊y⌋ - (a+b)*⌊z⌋
  have he : -20 ≤ e ∧ e ≤ 20 := by
    have aux (t : ℝ) {c : ℝ} (hc : 0 < c) :
        c * t - c ≤ c * ⌊t⌋ ∧ c * ⌊t⌋ ≤ c * t :=
      ⟨by linarith only [mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) hc],
       mul_le_mul_of_nonneg_left (Int.floor_le t) hc.le⟩
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hab' : (a:ℝ)+b ≤ 8 := by exact_mod_cast hab
    have : (-20:ℝ) ≤ e ∧ (e:ℝ) ≤ 20 := by
      unfold e
      push_cast
      constructor <;> linarith only [aux x ha', aux y hb', aux z (add_pos ha' hb'),
        hab', abs_le.mp h]
    exact_mod_cast this
  by_cases hx : (⌊x⌋ : ZMod 30) = ⌊z⌋
  · by_cases hy : (⌊y⌋ : ZMod 30) = ⌊z⌋
    · have : e = 0 := by
        apply small_zero (p := 30) _ (by rw [abs_lt]; omega)
        unfold e
        push_cast
        rw [hx, hy]; ring
      refine ⟨(⟨1, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simpa [offset, this] using sub_eq_zero.mp this
    · refine ⟨(⟨b, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simp [offset, hx, hy]; unfold e; ring
  · by_cases hy : (⌊y⌋ : ZMod 30) = ⌊z⌋
    · refine ⟨(⟨a, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simp [offset, hx, hy]; unfold e; ring
    · refine ⟨(⟨a+b, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simp [offset, hx, hy]; unfold e; ring

lemma hash_detect (p : ℕ) {x y z : ℝ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 8)
    (h : |a*x + b*y - ((a:ℝ)+b)*z| ≤ 10) :
    ∃ f, (a : ZMod p) * hash p f x + b * hash p f y = (a+b) * hash p f z := by
  obtain ⟨f,hf⟩ := exists_offset (a := a) (b := b) (x := x) (y := y) (z := z)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hab) (by push_cast; exact h)
  have := congrArg (fun i : ℤ => (i : ZMod p)) hf
  push_cast at this
  exact ⟨f,this⟩

end Thin

end OAI.NumberTheory.RankCircuits.Window
