module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Length

/-! Translations and rate. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem linear_of_monotone (f : ℝ →+ ℝ) (h : Monotone f) (x) : f x = f 1 * x := by
  have h0 : 0 ≤ f 1 := by simpa using h (show (0:ℝ) ≤ 1 from zero_le_one)
  have bound (x) : f x ≤ f 1 * x := by
    by_contra! k
    obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / (f x - f 1 * x))
    rw [div_lt_iff₀ (by linarith)] at hn
    have e : n • x ≤ ⌈(n:ℝ) * x⌉ • (1:ℝ) := by
      simpa using (Int.le_ceil ((n:ℝ) * x))
    have a := h e
    rw [map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul] at a
    have b := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one ((n:ℝ)*x)).le h0
    linarith
  exact le_antisymm (bound x) (by simpa using bound (-x))

namespace Lat

@[simp] theorem down_zero (L : T.Lat) : L.down 0 = L := by ext; simp [mem_down]

theorem down_down (L : T.Lat) (s t) :
    (L.down s).down t = L.down (s+t) := by
  ext x
  simp only [mem_down]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [roll_roll]; exact ⟨y,hy,rfl⟩
  · rintro ⟨_,hy,rfl⟩
    exact ⟨_, ⟨_,hy,rfl⟩, roll_roll ..⟩


theorem down_le (L : T.Lat) {s} (hs : 0 ≤ s) : L.down s ≤ L := by
  intro x hx
  obtain ⟨_,hy,rfl⟩ := mem_down.mp hx
  exact L.rolls hs hy

theorem down_anti (L : T.Lat) : Antitone L.down :=
  fun a _ h => by simpa [down_down] using (L.down a).down_le (sub_nonneg.mpr h)

theorem down_mono (s) : Monotone (fun L : T.Lat => L.down s) := by
  intro L K h x hx
  obtain ⟨_,hy,rfl⟩ := mem_down.mp hx
  exact roll_mem_down.mpr (h hy)

@[simp] theorem idx_down (L K : T.Lat) (s) :
    (L.down s).idx (K.down s) = L.idx K := by simp [idx]

theorem tail_down (s t) : (T.tail s).down t = T.tail (s+t) := by
  ext x
  obtain ⟨x,rfl⟩ := (T.roll t).surjective x
  simp

theorem tail_zero : T.tail 0 = 0 := rfl

private theorem len0 : len (0 : T.Lat) = 0 := by
  change (0 : T.Lat).idx 0 = 0
  rw [idx_eq, sub_self]

private theorem tail_rate (a) : -len (T.tail a) = T.rank * a := by
  let f : ℝ →+ ℝ := {
    toFun := fun a => -len (T.tail a)
    map_zero' := by rw [tail_zero,len0,neg_zero]
    map_add' := fun x y => by
      have e := idx_down (T.tail x) (T.tail 0) y
      rw [tail_down,tail_down,zero_add,idx_eq,idx_eq,tail_zero,len0] at e
      linarith }

  have m : Monotone f := fun _ _ h => neg_le_neg (len_mono (show T.tail _ ≤ T.tail _ from T.anti h))
  have e : f 1 = T.rank := by
    have k : T.tail 1 ≤ T.tail 0 := T.anti zero_le_one
    have h := idx_of_le k
    rw [idx_eq,(T.tailIso ..).vol_eq,tail_zero,len0,zero_sub] at h
    exact h
  change f a = _
  rw [linear_of_monotone f m a,e]

theorem len_down (L : T.Lat) (s) :
    len (L.down s) = len L - T.rank * s := by
  have e := idx_down L (T.tail 0) s
  rw [idx_eq,idx_eq,tail_down,zero_add,tail_zero,len0] at e
  linarith [tail_rate (T := T) s]

theorem shift_def (L : T.Lat) (s) : shift L s = L.down (-s) := rfl
@[simp] theorem rate_eq : rate T.Lat = T.rank := rfl

instance : ShiftLat T.Lat where
  rate_nonneg := T.rank_nonneg
  shift_zero L := by simp [shift_def]
  shift_shift L s t := by simp [shift_def,down_down,add_comm]
  len_zero := by change (0 : T.Lat).idx 0 = 0; rw [idx_eq, sub_self]
  len_shift L s := by simp [shift_def,len_down]
  shift_mono _ := down_mono _
  monotone_shift L _ _ h := L.down_anti (neg_le_neg h)


theorem anchor_def (s) : anchor s = T.tail (-s) := by
  simpa using! tail_down (T := T) 0 (-s)

theorem capped (L : T.Lat) : Capped L := by
  obtain ⟨a,ha⟩ := L.lower
  obtain ⟨b,hb⟩ := L.upper
  refine ⟨-a,-b,?_,?_⟩ <;> rw [anchor_def,neg_neg]
  · exact ha
  · exact hb

theorem vol_down (L : T.Lat) {s} (hs : 0 ≤ s) :
    (L.window (L.down s)).vol = M.unit * (T.rank * s) := by
  rw [vol_window, gap, inf_eq_right.mpr (L.down_le hs), len_down, sub_sub_cancel]

end Lat

theorem tail_anti : Antitone T.tail := fun _ _ h => T.anti h

theorem vol_bar {a b} (h : a ≤ b) :
    (T.bar a b).vol = M.unit * (T.rank * (b-a)) := by
  simpa only [Lat.tail_down,add_sub_cancel, (T.tailIso a b).vol_eq]
    using (T.tail a).vol_down (sub_nonneg.mpr h)

end OAI.NumberTheory.ShaFiniteness.Tower
