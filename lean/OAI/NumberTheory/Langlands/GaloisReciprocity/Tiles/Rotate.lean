module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Readout
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Grading rotations

Translations by large static flags, then back by their opposites.
If a static test transforms in this grading preserving norm,
its pairing against a small vector can only increase up to
an error controlled by the squared norm divided by grading scale.

Also: the first grade is close to an ideal static temperature,
with squared distance bounded by the defect of a frame. The sharp
error using *defect*, not norm, matters for handling very different
tier sizes as well as high-accuracy chaining.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A : Alphabet} {S : Static}

structure Turn (S : Static) (A : Alphabet) where
  d : S.Flag A
  e : S.Flag A

namespace Turn

variable (g : Turn S A) {x y : S.Flag A}

def Good : Prop := g.d + g.e = 0

def Takes (x y : S.Flag A) : Prop := Transforms g.d g.e x y

def run (X : Screen S) (k : ℝ) (z : X.Flag A) : X.Flag A :=
  z + X.play (g.d.scale k) + X.play (g.e.scale k)

lemma step {R : Rack} (u v w : R.Flag A) : dist (u+w) (v+w) ≤ dist u v := by
  rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  simpa using dist_coneAdd_le u w v w

lemma run_contract (X : Screen S) (k : ℝ) (z w : X.Flag A) :
    dist (g.run X k z) (g.run X k w) ≤ dist z w :=
  (step ..).trans (step ..)

lemma scale_add (x y : S.Flag A) (k : ℝ) :
    (x+y).scale k = x.scale k + y.scale k := by
  simp only [← Score2.dilate_eq, ← Score2.coneAdd_eq]
  rw [← dilate_clamp, ← dilate_clamp k x, ← dilate_clamp k y,
    dilate_coneAdd _ _ (le_max_right ..)]

lemma run_zero (X : Screen S) (hg : g.Good) (k : ℝ) :
    g.run X k 0 = 0 := by
  rw [run, zero_add, ← Screen.play_add, ← scale_add, hg, Score2.zero_scale,
    Screen.play_zero]

lemma run_norm (X : Screen S) (hg : g.Good) (k : ℝ) (z : X.Flag A) :
    dist (g.run X k z) 0 ≤ dist z 0 := by
  simpa only [g.run_zero X hg] using g.run_contract X k z 0

lemma run_scaled (X : Screen S) (k : ℝ) (h : g.Takes x y) :
    g.run X k ((X.play x).scale k) = (X.play y).scale k := by
  rw [run, ← Screen.play_scale, ← Screen.play_add, ← Screen.play_add,
    ← scale_add, ← scale_add, h.1, h.2, Screen.play_scale]


lemma pair_run (X : Screen S) {k : ℝ} (hk : 0 < k) (h : g.Takes x y) (z : X.Flag A) :
    pairing z (X.play x) ≤ pairing (g.run X k z) (X.play y) + dist z 0 ^ 2 / (2*k) := by
  have e : dist x 0 = dist y 0 := by
    rw [← dist_coneAdd_right x g.d, Score2.coneAdd_eq, h.1, ← Score2.coneAdd_eq,
      dist_coneAdd_right]
  have e' : dist (X.play x) 0 = dist (X.play y) 0 := by
    rw [← X.play_zero, Screen.dist_play, Screen.dist_play, e]
  have hd := pow_le_pow_left₀ dist_nonneg (g.run_contract X k z ((X.play x).scale k)) 2
  rw [g.run_scaled X k h, dist_sq_eq, dist_sq_eq z, ← Score2.dilate_eq,
    ← Score2.dilate_eq, pairing_dilate_right _ _ hk.le, pairing_dilate_right _ _ hk.le,
    dist_dilate_zero _ hk.le, dist_dilate_zero _ hk.le, e'] at hd
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [hd, sq_nonneg (dist (g.run X k z) 0)]

end Turn

namespace Drum

variable (D : Drum A) (C : Climate S)

def first (s : Side) (R : Alphabet) : Turn S (A.prod R) where
  d := D.raise s C R
  e := D.descend s C R

/-- The ideal static temperature after the first grade:
`a` copies of full heat minus coarse heat. -/
def heater (a : ℝ) : S.Flag A :=
  D.stripe C ((a-1)*D.amp) (a*D.amp)

variable {C} (h : C.Valid)
include h

lemma first_good (s : Side) (R : Alphabet) : (D.first C s R).Good :=
  D.track_opposite h ..

private lemma stripe_dist (X : Screen S) (z : X.Flag A)
    {k : ℝ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    dist (z + X.play (D.stripe C (k*D.amp) 0))
      (X.play (D.stripe C ((a-1+k)*D.amp) (a*D.amp))) ≤
      dist (z + X.play (D.low C)) ((X.play (D.full C)).scale a) := by
  have e : z + X.play (D.low C) + X.play (D.stripe C ((k-1)*D.amp) 0) =
      z + X.play (D.stripe C (k*D.amp) 0) := by
    have he := coneAdd_flow z (X.play (D.low C)) zero_le_one (sub_nonneg.mpr hk)
    rw [show 1+(k-1) = k by ring, one_dilate, Score2.dilate_eq, Score2.dilate_eq,
      ← Screen.play_scale, ← Screen.play_scale, D.low_eq h,
      D.stripe_scale h _ _ (sub_nonneg.mpr hk), D.stripe_scale h _ _ (zero_le_one.trans hk),
      mul_zero, mul_zero] at he
    simpa only [Score2.coneAdd_eq, D.low_eq h] using he
  have e' : (X.play (D.full C)).scale a + X.play (D.stripe C ((k-1)*D.amp) 0) =
      X.play (D.stripe C ((a-1+k)*D.amp) (a*D.amp)) := by
    rw [← Screen.play_scale, D.full_eq h, D.stripe_scale h _ _ ha, ← Screen.play_add,
      D.stripe_add h, add_zero, ← add_mul, show a+(k-1) = a-1+k by ring]
  rw [← e, ← e']
  exact Turn.step ..

omit h in
private lemma adjoin_split {R : Alphabet} (X : Screen S) (z : X.Flag A)
    (U : S.Flag A) (V : S.Flag R) :
    X.run (.left A R) z + X.play (U ⋈ₛ V) = X.adjoin (z + X.play U) V := by
  rw [weave, Screen.play_add, Screen.play_run, Screen.play_run]
  simpa only [Screen.adjoin_zero, zero_add] using! (X.adjoin_add z (X.play U) 0 V).symm

theorem dist_heater (s : Side) (R : Alphabet) (X : Screen S) (z : X.Flag A)
    {k : ℝ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    dist ((D.first C s R).run X k (X.run (.left A R) z))
      (X.play (S.run (.left A R) (D.heater C a))) ≤
      dist (z + X.play (D.low C)) ((X.play (D.full C)).scale a) := by
  let U := S.run (.left A R) (D.heater C a)
  let d := D.track C s R (k*D.amp) 0
  let e := D.track C s R (-(k*D.amp)) (-0)
  have hr : (D.first C s R).run X k (X.run (.left A R) z) =
      X.run (.left A R) z + X.play d + X.play e := by
    unfold Turn.run first raise descend d e
    simp only [D.track_scale h s R _ _ (zero_le_one.trans hk), mul_neg, mul_zero]
  have hU : X.play U + X.play d + X.play e = X.play U := by
    unfold U heater d e
    rw [← Screen.play_add, ← Screen.play_add, stripe_stack D s R]
    exact congrArg _ (D.stack_cancel h _ _ (placed_tag h ..) ..)
  change dist _ (X.play U) ≤ _
  rw [hr, ← hU]
  apply (Turn.step ..).trans
  unfold d U
  rw [track, adjoin_split, Screen.play_run, adjoin_split, X.dist_adjoin_left]
  rw [← Screen.play_add, heater, D.stripe_add h, add_zero, ← add_mul]
  exact D.stripe_dist h X z hk ha

end Drum

namespace Turn

/-- Abstract two-grade comparison. `t` becomes `v`, `u` is an extra test
added after this grade; `v+u` is near `w` and pairs well against a fixed
heater `p`; next grade turns `w` to erasure target `r`. Cost: squared
distance to heater, recoding error, and finite grading scale. -/
theorem compare (X : Screen S) (hx : X.rank = 1) (g g' : Turn S A) (hg : g.Good)
    {t u v w r p : S.Flag A}
    (ht : g.Takes t v) (hu : g.Takes u u) (hw : g'.Takes w r)
    {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k)
    (near : dist (v+u) w ^ 2 ≤ 4*ε)
    (heat : pairing p (v+u) - pairing p w ≤ 2*q*ε)
    (z : X.Flag A) :
    pairing z (X.play t) + pairing z (X.play u) ≤
      pairing (g'.run X k (g.run X k z)) (X.play r)
        + dist (g.run X k z) (X.play p) ^ 2 / (4*q)
        + 6*q*ε
        + 3 * (dist z 0 ^ 2 / (2*k)) := by
  let z' := g.run X k z
  have dx : dist z' 0 ^ 2 / (2*k) ≤ dist z 0 ^ 2 / (2*k) := by
    gcongr
    exact g.run_norm X hg k z
  have pair_play (a b : S.Flag A) : pairing (X.play a) (X.play b) = pairing a b := by
    unfold pairing; rw [← X.play_zero]
    simp only [Screen.dist_play, hx, one_mul]
  let d := dist z' (X.play p)
  let b := dist (v+u) w
  have cross : d*b ≤ d^2 / (4*q) + 4*q*ε := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have hb := mul_le_mul_of_nonneg_left (show b^2 ≤ 4*ε from near) (sq_nonneg q)
    linear_combination 4*hb + sq_nonneg (d-2*q*b)
  have h := le_of_abs_le (pairing_quadrilateral z' (X.play p) (X.play (v+u)) (X.play w))
  rw [pair_play, pair_play, Screen.dist_play, hx, one_mul] at h
  have ad : pairing z' (X.play v) + pairing z' (X.play u) ≤ pairing z' (X.play (v+u)) := by
    rw [Screen.play_add, ← Score2.coneAdd_eq, pairing_comm, pairing_comm z', pairing_comm z']
    exact pairing_coneAdd_ge ..
  linear_combination
    g.pair_run X hk ht z + g.pair_run X hk hu z + g'.pair_run X hk hw z' +
      dx + h + ad + heat + cross

end Turn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
