/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternMix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
open scoped Classical
variable {E : Env} {I J C : Obj.{0}}

abbrev Weight (I : Obj.{0}) :=
  I ⟶ᵢ ℕˢ

@[internal] def accent (w : Weight I) (s r : IPred I) : ℕˢ :=
  ★(Spectral.Pattern.accent w s r)

@[internal] def slice (w : Weight I) (u : IPred (IPred I)) (s : IPred I) (n : ℕˢ) :
    IPred (IPred I) :=
  ★(Spectral.Pattern.slice w u s n)

@[internal] def through (i : I) (u : IPred (IPred I)) : IPred (IPred I) :=
  ★(Spectral.Pattern.through i u)

@[internal] def away (i : I) (u : IPred (IPred I)) : IPred (IPred I) :=
  ★(Spectral.Pattern.away i u)

variable (c : ToneSpace E ⟶ᵢ C) (h : Book E J) (x : Book E I)
  (u : IPred (IPred I)) (e : Ink E I J)

variable [a : HFinite I] [b : HFinite J]

private theorem shift (y : Book E I) (i : I) (w : Weight I) (s t : IPred I) (d n : ℕˢ)
    (swap : ∀ j, j ≠ i → x j = y j) (one : y i = 1)
    (eq : ★(∀ r, Spectral.Pattern.accent w t r = (if r i then d else 0) + Spectral.Pattern.accent w s r)) :
    sing c h x (slice w u t n) e =
      sing c h y (slice w (away i u) s n) e +
      (if d ≤ n then x i else 0) * sing c h y (slice w (through i u) s (n-d)) e := by
  apply sing_lin
  intro r
  split
  · rename_i l
    standardize with a swap one eq l
    simpa only [ite_eq_left l] using Spectral.Pattern.stamp_swap i swap one eq u n r
  · rename_i l
    standardize with a swap one eq l
    simpa only [ite_eq_right l] using Spectral.Pattern.stamp_swap i swap one eq u n r

variable {m : ℕˢ} (w : Weight I) (s : IPred I) (i : I)
  (hi : i ∉ s) (p : Tab I m)

include hi

private theorem turn (n) :
    sing c h (mix x (plus i s) p) (slice w u (plus i s) n) e =
      sing c h (light x s p i) (slice w (away i u) s n) e +
      (if w i ≤ n then x i else 0) * sing c h (light x s p i)
        (slice w (through i u) s (n-w i)) e := by
  rw [shift c h _ u e (light x s p i) i w s _ (w i)]
  · rw [mix_apply,ite_eq_left (show i ∈ plus i s from by standardize; exact .inl rfl)]
  · intro k ne
    rw [light_apply,ite_eq_right ne,mix_apply,mix_apply]
    simp [ne]
  · rw [light_apply,ite_eq_left rfl]
  · standardize with a hi
    exact fun r => Spectral.Pattern.accent_next w s r i hi

private theorem tune (n) (j : HFin m) :
    sing c h (mix x s (set p i j)) (slice w u s n) e =
      sing c h (light x s p i) (slice w (away i u) s n) e +
      tick E j * sing c h (light x s p i) (slice w (through i u) s n) e := by
  rw [shift c h _ u e (light x s p i) i w s s 0]
  · rw [mix_apply,ite_eq_right hi,set_apply,ite_eq_left rfl,ite_eq_left (by standardize; exact Nat.zero_le _),
      tsub_zero]
  · intro k ne
    rw [light_apply,ite_eq_right ne,mix_apply,mix_apply,set_apply,ite_eq_right ne]
  · rw [light_apply,ite_eq_left rfl]
  · standardize; simp

theorem stepped (n) (j : HFin m) :
    sing c h (mix x (plus i s) p) (slice w u (plus i s) n) e =
      sing c h (mix x s (set p i j)) (slice w u s n) e +
      ((if w i ≤ n then x i * sing c h (light x s p i)
        (slice w (through i u) s (n-w i)) e else 0) -
        tick E j * sing c h (light x s p i) (slice w (through i u) s n) e) := by
  rw [turn c h x u e w s i hi,tune c h x u e w s i hi]
  split <;> standardize <;> ring

theorem tilted (n) (j k : HFin m) :
    sing c h (mix x s (set p i j)) (slice w u s n) e -
      sing c h (mix x s (set p i k)) (slice w u s n) e =
    (tick E j - tick E k) * sing c h (light x s p i) (slice w (through i u) s n) e := by
  rw [tune c h x u e w s i hi,tune c h x u e w s i hi]
  standardize; ring

omit hi a b in
theorem no_slice :
    slice (iconst I 0) u s 0 = u := by
  standardize; ext; simp [Spectral.Pattern.slice,Spectral.Pattern.accent]

theorem stepped_plain (j : HFin m) :
    sing c h (mix x (plus i s) p) u e =
      sing c h (mix x s (set p i j)) u e +
      (x i - tick E j) * sing c h (light x s p i) (through i u) e := by
  have eq := stepped c h x u e (iconst I 0) s i hi p 0 j
  rw [show (iconst I (0:ℕˢ)) i = 0 by standardize; rfl, ite_eq_left le_rfl,tsub_zero,
    no_slice,no_slice,no_slice] at eq
  rw [eq]; standardize; ring

theorem tilted_plain (j k : HFin m) :
    sing c h (mix x s (set p i j)) u e -
      sing c h (mix x s (set p i k)) u e =
    (tick E j - tick E k) * sing c h (light x s p i) (through i u) e := by
  simpa only [no_slice] using tilted c h x u e (iconst I 0) s i hi p 0 j k

end OAI.NumberTheory.RankCircuits.Harp.Pattern
