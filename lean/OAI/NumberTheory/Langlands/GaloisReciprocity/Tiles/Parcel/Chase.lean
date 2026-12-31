module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Mosaic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Hop

/-!
# Chasing a segment through the gate

We march in a slot in two modes (hidden and plain), then
specialize to a station via `f`. The gate rotates specializations.
It takes the hidden to the plain mode. The station arithmetic hop
is not on these marches, but under the gate it becomes a mixture
of two other slot paths. Thus distance comparison goes back down to
the slot, given sorting of `f` on path additions.

Abstract propagation only; station geometry and sensors come later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse


namespace Chase

open Analysis.Langlands

variable [Scope] [Clock]
  {R : ∀ [Tick], Rack} {S : ∀ [Tick], Static} {X : ∀ [Tick], Screen S}
  {A : ∀ [Tick], Alphabet} {ι : ∀ [Tick], Type}
  (m : ∀ [Tick], Mosaic X ι)
  (q : ∀ [Tick], ι → Port A A)
  (c : ∀ [Tick], ι → Bool)
  (f : ∀ [Tick], R.Flag A → X.Flag A)
  {h n : ∀ [Tick], ℕ}

/-- Specialization sorts the steps of a hop. -/
def Sorted (x : ∀ [Tick], R.Flag A) (s : ∀ [Tick], Fin h → R.Flag A) : Prop :=
  ∀ i : ∀ [Tick], Fin h,
    Hazy (f (hop x s i.succ)) (f (hop x s i.castSucc) + (f (s i)).scale h⁻¹)

/-- Specialization sorts each segment. -/
def Route (x : ∀ [Tick], R.Flag A) (s : ∀ [Tick], Fin n → Fin h → R.Flag A) : Prop :=
  ∀ i : ∀ [Tick], Fin n, Sorted f (march x s i.castSucc) (s i)

variable {m q c f} [∀ [Tick], NeZero h] [∀ [Tick], NeZero n]

lemma turn_march {x y : ∀ [Tick], R.Flag A}
    {s : ∀ [Tick], Fin n → Fin h → R.Flag A}
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (mn : Moderate base (glim fun [Tick] => (n : ℝ)))
    (hx : Route f x s) (hy : Route f y s)
    (start : Hazy (m.channels q (f x)) (f y))
    (fixes : ∀ (i : ∀ [Tick], Fin n) (j : ∀ [Tick], Fin h),
      Often (m.channels q (f (s i j)) = f (s i j)))
    (i : ∀ [Tick], Fin (n+1)) :
    Hazy (m.channels q (f (march x s i))) (f (march y s i)) := by
  have p := march_shadow f y s (f y) (fun i j => f (s i j)) mn mh hy i
  rw [gap_self] at p
  have r : Hazy (f (march y s i)) (march (f y) (fun i j => f (s i j)) i) :=
    le_antisymm p (gap_nonneg ..)
  refine Hazy.trans ?_ r.symm
  refine le_antisymm ?_ (gap_nonneg ..)
  refine (march_shadow (fun a => m.channels q (f a)) x s _ _ mn mh ?_ i).trans_eq start
  intro i j
  refine (Mosaic.channels_hazy m q (hx i j)).trans (hazy_of_eq ?_)
  pulse [fixes i j] with fix
  rw [Mosaic.channels_add, Mosaic.channels_scale, fix]

lemma turn_hop {x : ∀ [Tick], X.Flag A} {y : ∀ [Tick], R.Flag A}
    {s : ∀ [Tick], Bool → Fin h → R.Flag A} {r : ∀ [Tick], Fin h → X.Flag A}
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (hy : ∀ k, Sorted f y (s k))
    (start : Hazy (m.channels q x) (f y))
    (step : ∀ j : ∀ [Tick], Fin h, Hazy (m.channels q (r j)) (m.mix c (fun k => f (s k j))))
    (j : ∀ [Tick], Fin (h+1)) :
    Hazy (m.channels q (hop x r j)) (m.mix c (fun k => f (hop y (s k) j))) := by
  apply Hazy.symm
  refine le_antisymm ?_ (gap_nonneg ..)
  have map : ∀ [Tick], m.channels q (hop x r j) =
      hop (m.channels q x) (fun j => m.channels q (r j)) j :=
    hop_map _ _ _ _ (fun i z => by rw [Mosaic.channels_add, Mosaic.channels_scale]) _
  simp only [map]
  let w : ∀ [Tick], Fin (h+1) → X.Flag A :=
    fun t => m.mix c (fun k => f (hop y (s k) t))
  have init : Hazy (w 0) (m.channels q x) := by
    simpa only [w, hop_zero, Mosaic.mix_const] using start.symm
  refine (hop_shadow w _ _ mh ?_ j).trans_eq init
  intro i
  refine (Mosaic.mix_hazy m c (x := fun k => f (hop y (s k) i.succ))
    (y := fun k => f (hop y (s k) i.castSucc) + (f (s k i)).scale h⁻¹)
    (fun k => hy k i)).trans ?_
  refine Hazy.trans (hazy_of_eq ?_)
    ((Hazy.refl _).plus ((step i).symm.scale hinv_nn hinv_moderate))
  pulse
  rw [m.mix_add c (fun k => f (hop y (s k) i.castSucc))
    (fun k => (f (s k i)).scale h⁻¹), m.mix_scale c (fun k => f (s k i))]

lemma gap_le {x z : ∀ [Tick], X.Flag A} {y : ∀ [Tick], R.Flag A}
    {w : ∀ [Tick], Bool → R.Flag A}
    (contr : ∀ u v : ∀ [Tick], R.Flag A, gap (f u) (f v) ≤ gap u v)
    (e : Hazy (m.channels q x) (f y))
    (a : Hazy (m.channels q z) (m.mix c (fun k => f (w k)))) :
    gap x z ≤ gap y (w false) + gap y (w true) := by
  rw [← Mosaic.channels_gap m q, e.gsubst, gap_comm, a.gsubst, gap_comm]
  have t := Mosaic.mix_gap m c (fun _ => f y) (fun k => f (w k))
  simp only [Mosaic.mix_const] at t
  exact t.trans (add_le_add (contr _ _) (contr _ _))

lemma pressure_drop {k : HR} {x z center : ∀ [Tick], X.Flag A}
    {s : ∀ [Tick], Fin h → X.Flag A}
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (hc : Limited (gap center 0))
    (step : ∀ j : ∀ [Tick], Fin h, 0 ≤ dot (s j) center)
    (close : Negligible k (gap z (hop x s (Fin.last h)))) :
    Negligible k (max (dot x center - dot z center) 0) := by
  let y : ∀ [Tick], X.Flag A := hop x s (Fin.last h)
  have hy : Moderate base (gap z y) := close.infinitesimal.limited.moderate
  have p := (dot_lip hy (show Tame center from hc.moderate))
  have hxy : dot x center ≤ dot y center := hop_dot x center s mh step _
  apply (close.mul_moderate hc.moderate).mono
  apply leO_of_abs_le
  rw [abs_of_nonneg (le_max_right ..)]
  refine max_le ?_ (abs_nonneg _)
  exact (sub_le_sub_right hxy _).trans ((by rw [abs_sub_comm]; exact le_abs_self _ :
      dot y center - dot z center ≤ |dot z center - dot y center|).trans
        (p.trans (le_abs_self _)))

lemma ink_max (a b : ∀ [Tick], ℝ) : ink (max a b) = max (ink a) (ink b) := by
  rcases le_total (glim a) (glim b) with h|h
  · rw [max_eq_right (ink_le h)]
    apply ink_congr; pulse [h] with h; exact max_eq_right h
  · rw [max_eq_left (ink_le h)]
    apply ink_congr; pulse [h] with h; exact max_eq_left h

lemma total_drop {k : HR} (mk : Moderate base k)
    (mn : Moderate k (glim fun [Tick] => (n : ℝ)))
    (u : ∀ [Tick], Fin (n+1) → ℝ)
    (step : ∀ i : ∀ [Tick], Fin n,
      Negligible k (max (ink (u i.castSucc) - ink (u i.succ)) 0)) :
    Negligible k (max (ink (u 0) - ink (u (Fin.last n))) 0) := by
  let d : ∀ [Tick], Fin n → ℝ := fun i => max (u i.castSucc - u i.succ) 0
  obtain ⟨i,h⟩ := Often.choose (p := fun i =>
      u 0 - u (Fin.last n) ≤ n * d i) (by
    pulse
    obtain ⟨i,h⟩ := climb_step (fun j => -u j)
    specialize h (Fin.last n)
    simp only [Fin.val_last, neg_sub_neg] at h
    exact ⟨i, le_trans (by linarith)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg n))⟩)
  have e : Negligible k (ink (d i)) := by
    unfold d
    rw [ink_max, ink_sub, ink_zero]
    exact step i
  have g : Negligible k (glim (d i)) := by
    simpa using (mk.of_negligible (ink_gap (d i))).add e
  have r := mn.mul_negligible g
  rw [← glim_mul] at r
  have a : Negligible k (ink (n * d i)) := by
    simpa using r.sub (mk.of_negligible (ink_gap (n * d i)))
  apply a.mono
  apply leO_of_abs_le
  rw [abs_of_nonneg (le_max_right ..), ← ink_sub]
  exact max_le ((ink_le (by pulse [h] with h; exact h)).trans (le_abs_self _))
    (abs_nonneg _)

end Chase

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
