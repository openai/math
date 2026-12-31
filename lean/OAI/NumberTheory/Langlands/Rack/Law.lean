module

import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.Rack.Calls
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import Mathlib.Tactic.LinearCombination

/-!
# Contractions and heating via transfer
-/

namespace OAI.NumberTheory.Langlands.Rack

universe u v

variable {Ω : Type v} {J : JensenTest Ω} {X : Type u} [MetricSpace X]

private theorem unique_cut [CAT0 X] {a b p q : X}
    (h : dist a p + dist p b = dist a b)
    (l : dist a q ≤ dist a p)
    (r : dist q b ≤ dist p b) :
    q = p := by
  rcases (dist_nonneg (x := a) (y := p)).eq_or_lt with h₁ | h₁
  · exact (dist_le_zero.mp (l.trans_eq h₁.symm)).symm.trans (dist_eq_zero.mp h₁.symm)
  have hl : dist a p ≤ dist a b := by rw [← h]; exact le_add_of_nonneg_right dist_nonneg
  have hp := h₁.trans_le hl
  let t := dist a p / dist a b
  have ht : 0 ≤ t := div_nonneg h₁.le hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr hl
  have el : t * dist a b = dist a p := div_mul_cancel₀ _ hp.ne'
  have er : (1 - t) * dist a b = dist p b := by rw [sub_mul, el, one_mul]; linarith
  rw [dist_comm a q] at l
  exact (eq_interp ht ht' (l.trans_eq el.symm) (r.trans_eq er.symm)).trans
    (eq_interp ht ht' (le_of_eq ((dist_comm p a).trans el.symm)) er.symm.le).symm

variable [Lattice X] [Ranked X] [BT X] [BTMetric X]
  (T : Transfer J X) {x y : Ω → X}

private theorem shifted (bx : HasBound x) (by' : HasBound y)
    {τ} (hτ : τ ∈ J.h) (t : ℝ) :
    gap (T x) (shift (T y) (τ J.center * t)) ≤
      J.source (fun s ↦ gap (x s) (shift (y s) (τ s * t))) := by
  simp only [mul_comm _ t]
  have hh : (fun s ↦ t * τ s) ∈ J.h := J.h.smul_mem _ hτ
  rw [← T.map_shift by' hh]
  exact T.gap_le bx (by'.btShift (J.bounded hh))

private theorem weighted (bx : HasBound x) (by' : HasBound y)
    {τ} (hτ : τ ∈ J.h) (ht : ∀ s, 0 ≤ τ s) (hp : 0 < τ J.center)
    {C} (h : ∀ s, dist (x s) (y s) ≤ C * τ s) :
    dist (T x) (T y) ^ 2 ≤ τ J.center * J.source (fun s ↦ dist (x s) (y s) ^ 2 / τ s) :=
  (div_le_iff₀' hp).mp
    (dist_sq_compare _ bx by' (J.bounded hτ) hp ht h
      (fun t _ ↦ shifted T bx by' hτ t)
      (fun t _ ↦ shifted T by' bx hτ t))

private theorem contract (bx : HasBound x) (by' : HasBound y)
    {d} (hd : d ∈ J.h) (h : ∀ s, dist (x s) (y s) ≤ d s) :
    dist (T x) (T y) ≤ d J.center := by
  refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
  let τ s := d s + ε
  have hp s : 0 < τ s := add_pos_of_nonneg_of_pos (dist_nonneg.trans (h s)) hε
  have ht s := (hp s).le
  have hτ : τ ∈ J.h := J.h.add_mem hd (J.const_mem ε)
  have h' s : dist (x s) (y s) ≤ 1 * τ s := by
    rw [one_mul]
    exact (h s).trans (le_add_of_nonneg_right hε.le)
  refine le_of_sq_le_sq ((weighted T bx by' hτ ht (hp _) h').trans ?_) (ht _)
  change _ ≤ (τ J.center)^2
  rw [sq, ← J.harmonic hτ]
  refine mul_le_mul_of_nonneg_left (J.source.mono (sq_hasBound (fun _ ↦ dist_nonneg)
    (J.bounded hτ) ht h') (J.bounded hτ) (fun s ↦ ?_)) ?_
  · simpa only [one_pow, one_mul] using sq_bound dist_nonneg (ht s) (h' s)
  rw [J.harmonic hτ]
  exact ht _

private theorem segment [CAT0 X] {z} (bx : HasBound x) (by' : HasBound y)
    (hx : T x = x J.center) (hy : T y = y J.center)
    (h : ∀ s, dist (x s) (z s) + dist (z s) (y s) = dist (x s) (y s))
    (hxz : (fun s ↦ dist (x s) (z s)) ∈ J.h)
    (hzy : (fun s ↦ dist (z s) (y s)) ∈ J.h) :
    T z = z J.center := by
  have bz := by'.of_dist (J.bounded hzy)
  have h₁ := contract T bx bz hxz (fun _ ↦ le_rfl)
  have h₂ := contract T bz by' hzy (fun _ ↦ le_rfl)
  rw [hx] at h₁
  rw [hy] at h₂
  exact unique_cut (h _) h₁ h₂

section Heat

variable {τ : Ω → ℝ} (hτ : J.Scale τ) (ξ : Ω → Tits X)
  {d : ℝ} (speed : ∀ s, dist (ξ s) 0 = d)

omit [Lattice X] [Ranked X] [BT X] [BTMetric X] in
include hτ speed in
private theorem d_ray (o : Ω → X) {t : ℝ} (ht : 0 ≤ t) (s : Ω) :
    dist ((ξ s).ray (o s) (t * τ s)) (o s) = (t * d) * τ s := by
  have hs := mul_nonneg ht (hτ.nonneg s)
  have := (ξ s).dist_ray (o s) hs le_rfl
  simpa only [Tits.ray_zero, sub_zero, abs_of_nonneg hs, speed s, mul_right_comm t (τ s)]
    using this

omit [Lattice X] [Ranked X] [BT X] [BTMetric X] in
include hτ in
private theorem bound {o : Ω → X} (bo : HasBound o)
    {C} (bx : ∀ s, dist (x s) (o s) ≤ C * τ s) : HasBound x :=
  bo.of_dist ((HasBound.const 0).mono ((J.bounded hτ.mem).const_mul C)
    (fun _ ↦ dist_nonneg) bx)

section
omit [Lattice X] [Ranked X] [BT X] [BTMetric X]

private lemma lower (ξ : Tits X) (o x : X) {t} (ht : 0 ≤ t) :
    t^2 * dist ξ 0 ^ 2 + 2*t * ξ.busemann o x ≤ dist x (ξ.ray o t) ^ 2 := by
  rcases ht.eq_or_lt with rfl|h
  · simp
  rw [← le_sub_iff_add_le', ← le_div_iff₀' (show 0 < 2*t by positivity)]
  exact ξ.busemann_le_Q o x h
end

variable [CAT0 X]

section
omit [Lattice X] [Ranked X] [BT X] [BTMetric X]

private lemma upper (ξ : Tits X) (o x : X) {t} (ht : 0 ≤ t) :
    dist x (ξ.ray o t) ^ 2 ≤
      t^2 * dist ξ 0 ^ 2 + 2*t * ξ.busemann o x + dist x o ^ 2 := by
  rw [dist_comm x,dist_comm x]
  linear_combination ξ.dist_ray_sq_le o x ht

private theorem estimate_one (ξ : Tits X) {o y : X} {C t a d : ℝ}
    (speed : dist ξ 0 = d)
    (ha : 0 ≤ a) (hy : dist y o ≤ C * a) (ht : 0 ≤ t) :
    dist y (ξ.ray o (t * a)) ^ 2 / a ≤ (t^2 * d^2 + C^2) * a + 2*t * ξ.busemann o y := by
  rcases ha.eq_or_lt with h | h
  · have hz : dist y o = 0 := le_antisymm (by simpa only [← h, mul_zero] using hy) dist_nonneg
    simp [← h, dist_eq_zero.mp hz]
  rw [div_le_iff₀ h]
  have hf := upper ξ o y (mul_nonneg ht ha)
  rw [speed] at hf
  linear_combination hf + pow_le_pow_left₀ dist_nonneg hy 2
end

include hτ speed in
/-- Heating comparison: Busemann is subharmonic through transfer.
Test against a far ray point at amplitude-proportional distance and
look at the leading correction to squared distance. -/
private theorem busemann_le
    {o : Ω → X} (bo : HasBound o)
    (ho : ∀ t, 0 ≤ t → T (fun s ↦ (ξ s).ray (o s) (t * τ s)) =
      (ξ J.center).ray (o J.center) (t * τ J.center))
    {C} (bx : ∀ s, dist (x s) (o s) ≤ C * τ s) :
    (ξ J.center).busemann (o J.center) (T x) ≤
      J.source (fun s ↦ (ξ s).busemann (o s) (x s)) := by
  have bτ := J.bounded hτ.mem
  have bx' := bound hτ bo bx
  have bb : HasBound (fun s ↦ (ξ s).busemann (o s) (x s)) :=
    ((bx'.dist bo).const_mul d).mono_norm fun s ↦ by
      rw [Real.norm_eq_abs, ← speed s]
      rw [mul_comm,dist_comm]
      exact Tits.abs_busemann ..

  by_contra! h
  let c := J.center
  let δ := (ξ c).busemann (o c) (T x) - J.source (fun s ↦ (ξ s).busemann (o s) (x s))
  have hδ : 0 < δ := sub_pos.mpr h
  have hp : 0 < τ c := hτ.pos
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 ≤ t ∧ C^2 * τ c < 2*t * δ := by
    obtain ⟨t, ht⟩ := exists_gt (C^2 * τ c / δ)
    refine ⟨t/2, div_nonneg (le_trans (by positivity) ht.le) zero_le_two, ?_⟩
    simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using (div_lt_iff₀ hδ).mp ht
  let z s := (ξ s).ray (o s) (t * τ s)
  have dz s : dist (z s) (o s) ≤ t * d * τ s := (d_ray hτ ξ speed o ht s).le
  have dx s : dist (x s) (z s) ≤ (C + t * d) * τ s := by
    rw [add_mul]
    exact (dist_triangle ..).trans (add_le_add (bx s) ((dist_comm ..).trans_le (dz s)))
  have hw := weighted T bx' (bound hτ bo dz) hτ.mem hτ.nonneg hτ.pos dx
  have hz : T z = (ξ c).ray (o c) (t * τ c) := ho t ht
  rw [hz] at hw
  have hl := lower (ξ c) (o c) (T x) (mul_nonneg ht hp.le)
  rw [speed] at hl
  have hu := J.source.mono
    (sq_hasBound (fun _ ↦ dist_nonneg) bτ hτ.nonneg dx)
    ((bτ.const_mul (t^2 * d^2 + C^2)).add (bb.const_mul (2*t)))
    (fun s ↦ estimate_one _ (speed s) (hτ.nonneg s) (bx s) ht)
  rw [Mean.add, Mean.const_mul, Mean.const_mul, J.harmonic hτ.mem] at hu

  apply ht'.not_ge
  apply le_of_mul_le_mul_left _ hp
  unfold δ
  have hi := hl.trans (hw.trans (mul_le_mul_of_nonneg_left hu hp.le))
  dsimp only [c] at hi ⊢
  linear_combination hi

include hτ speed in
private theorem heated
    {o : Ω → X} (bo : HasBound o)
    {C} (bx : ∀ s, dist (x s) (o s) ≤ C * τ s)
    (ho : ∀ t, 0 ≤ t → T (fun s ↦ (ξ s).ray (o s) (t * τ s)) =
      (ξ J.center).ray (o J.center) (t * τ J.center))
    (hx : T x = x J.center)
    {t} (ht : 0 ≤ t) :
    dist (T (fun s ↦ (ξ s).ray (x s) (t * τ s)))
        ((ξ J.center).ray (x J.center) (t * τ J.center)) ^ 2 ≤
      2 * (t * τ J.center) * (J.source (fun s ↦ (ξ s).busemann (o s) (x s)) -
        (ξ J.center).busemann (o J.center) (x J.center)) := by
  let y s := (ξ s).ray (x s) (t * τ s)
  have dy s : dist (y s) (x s) ≤ t * d * τ s := (d_ray hτ ξ speed x ht s).le
  have dyo s : dist (y s) (o s) ≤ (t * d + C) * τ s := by
    rw [add_mul]
    exact (dist_triangle ..).trans (add_le_add (dy s) (bx s))
  have hd := contract T (bound hτ bo dyo) (bound hτ bo bx)
    (d := (fun s ↦ t * d * τ s)) (J.h.smul_mem _ hτ.mem) dy
  rw [hx] at hd

  have hb := busemann_le T hτ ξ speed bo ho dyo
  have hy s : (ξ s).busemann (o s) (y s) =
      (ξ s).busemann (o s) (x s) - t * τ s * d ^ 2 := by
    rw [← speed s]
    exact Tits.busemann_ray' _ _ _ (mul_nonneg ht (hτ.nonneg s))
  rw [J.source.congr hy, Mean.sub, Mean.mul_const, Mean.const_mul, J.harmonic hτ.mem] at hb

  have ht' := mul_nonneg ht hτ.pos.le
  refine (upper _ _ (T y) ht').trans ?_
  rw [← Tits.busemann_sub _ (o J.center), speed]
  linear_combination pow_le_pow_left₀ dist_nonneg hd 2 +
    mul_le_mul_of_nonneg_left hb (mul_nonneg zero_le_two ht')

end Heat

private theorem proves [CAT0 X] : T.Law where
  dist_sq_le {x y} bx by' := by
    obtain ⟨C, h⟩ := (bx.dist by').upper
    simpa only [Pi.one_apply, one_mul, div_one] using weighted T bx by'
      J.scale_one.mem J.scale_one.nonneg J.scale_one.pos (C := C)
      (fun s ↦ by simpa only [Pi.one_apply, mul_one] using h s)
  dist_sq_weighted bx by' _ hτ := weighted T bx by' hτ.mem hτ.nonneg hτ.pos
  dist_le bx by' := contract T bx by'
  map_segment bx by' := segment T bx by'
  heat_estimate hτ ξ _ speed := heated T hτ ξ speed
  map_ray ξ _ speed {o x} bo bx ho hx hb t := by
    rcases le_total t 0 with ht|ht
    · simpa only [Tits.ray_nonpos _ _ ht]
    obtain ⟨C, h⟩ := (bx.dist bo).upper
    have hh := heated T J.scale_one ξ speed bo (C := C)
      (fun s ↦ by simpa only [Pi.one_apply, mul_one] using h s)
      (by simpa only [Pi.one_apply, mul_one] using ho) hx ht
    rw [hb, sub_self, mul_zero] at hh
    simpa only [Pi.one_apply, mul_one, sq_eq_zero_iff, dist_eq_zero] using
      le_antisymm hh (sq_nonneg _)

public theorem transferAPI : TransferAPI :=
  ⟨fun T ↦ proves T⟩

end OAI.NumberTheory.Langlands.Rack
