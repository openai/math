module

import Mathlib.MeasureTheory.Measure.Haar.Unique

public import OAI.NumberTheory.ShaFiniteness.Activation.Wedge
public import OAI.NumberTheory.ShaFiniteness.Flags.Push
public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Activation
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set

/-- Cutoff for detecting leakage. -/
@[money_unfold] def scope (u : Param) : ℝ := u.L ^ (0.1:ℝ)

abbrev band (u : Param) := Icc (-scope u) (scope u)

lemma scope_pos (u : Param) : 0 < scope u := by money

/-- Total defect charged to a place. -/
def leak (u : Param) (δ : ℝ → ℝ) : ℝ := ∫ t in band u, δ t

variable {u : Param} {X : Type*} [Flags X]

private lemma rebound (y f n h : X)
    (s : size n ^ 2 = size f ^ 2)
    (d : dist y h ^ 2 ≤ size f ^ 2)
    (o : 0 ≤ pair n y) (p : size f ^ 2 ≤ pair f h) :
    dist y (cadd h n) ^ 2 ≤ 2 * size (cadd f n) * size h := by
  rw [dist_comm, dist_sq_eq, size_sq_cadd]
  rw [dist_comm, dist_sq_eq] at d
  linarith only [d, o, p, s, pair_cadd f n h, pair_cadd h n y,
    OAI.NumberTheory.HeckeWeil.AR.pair_comm n h, pair_le (cadd f n) h]

lemma shift_compare {T : X → X} (h : Isometry T) (x y : X) :
    dist (T x) x ≤ dist (T y) y + 2 * dist x y := by
  refine (dist_triangle4 (T x) (T y) y x).trans_eq ?_
  rw [h.dist_eq, dist_comm y x]
  ring

/-- Leakage of a complementary-cut pair on a reduced bar. -/
structure Leakage (u : Param) (m : ℝ) (f n : X)
    (e : Obj X → Obj X) (δ : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ m
  auto : Embed 1 e
  tail_f : dist f (clip f (-scope u) (scope u)) ^ 2 ≤ m / u.L ^ (0.5:ℝ)
  tail_n : dist n (clip n (-scope u) (scope u)) ^ 2 ≤ m / u.L ^ (0.5:ℝ)
  center : len (clip f (-scope u) (scope u)) + len (clip n (-scope u) (scope u)) = 0
  integrable : IntegrableOn δ (band u)
  shield (t : ℝ) (ht : t ∈ band u) : let A := cut f t; let B := cut n (-t)
    len A + len B = rate X ∧
    ∃ H, e H = H ∧ gap B H ≤ δ t ∧ len (A ⊓ H) ≤ m / u.L ^ (0.9:ℝ)

namespace Leakage

variable {m : ℝ} {f n : X} {e : Obj X → Obj X} {δ : ℝ → ℝ}
variable (k : Leakage u m f n e δ)
include k

lemma leak_nonneg : 0 ≤ leak u δ := by
  refine setIntegral_nonneg measurableSet_Icc fun t ht => ?_
  obtain ⟨_, _, _, h, _⟩ := k.shield t ht
  exact (gap_nonneg ..).trans h

lemma control {g : ℝ → ℝ} (hint : IntegrableOn g (band u))
    (hle : ∀ t ∈ band u, g t ≤ 2 * δ t + m / u.L ^ (0.9:ℝ)) :
    ∫ t in band u, g t ≤ 2 * leak u δ + m / u.L ^ (0.79:ℝ) := by
  refine (setIntegral_mono_on hint ((k.integrable.const_mul _).add (integrable_const _))
      measurableSet_Icc hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (k.integrable.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  exact add_le_add le_rfl (by money only [k.nonneg])

lemma overlap :
    ∫ t in band u, len (cut f t ⊓ cut n (-t)) ≤
      2 * leak u δ + m / u.L ^ (0.79:ℝ) := by
  refine k.control (gap_cadd_clip f n (scope_pos _).le).1 fun t ht => ?_
  obtain ⟨-, H, -, hb, ha⟩ := k.shield t ht
  have h := (sub_le_gap _ _).trans (gap_inf_left_le (cut f t) (cut n (-t)) H)
  linarith only [h, hb, ha, gap_nonneg (cut n (-t)) H]

lemma displacement :
    ∫ t in band u, gap (cut (push e n : X) t) (cut n t) ≤
      2 * leak u δ + m / u.L ^ (0.79:ℝ) := by
  have hp := (volume : Measure ℝ).measurePreserving_neg
  have hm : MeasurableEmbedding (fun t : ℝ => -t) := measurableEmbedding_neg
  have hband : Neg.neg ⁻¹' band u = band u := by ext; simp [band, neg_le, and_comm]
  have hint := (hp.integrableOn_comp_preimage hm).mpr
    ((@integrable_gap_cut X inferInstance inferInstance (push e n : X) n).integrableOn (s := band u))
  rw [← hp.setIntegral_preimage_emb hm, hband]
  rw [hband] at hint
  refine k.control hint fun t ht => ?_
  simp only [k.auto.toPush.cut_push]
  obtain ⟨hc, H, he, hb, ha⟩ := k.shield t ht
  rw [← total_obj] at hc
  refine (gap_triangle _ H _).trans ?_
  have hg := k.auto.gap_eq (cut n (-t)) H
  rw [he] at hg
  linarith only [hb, ha, hc, hg, len_le_total (cut f t ⊔ H),
    len_val (cut f t) H, gap_sub_rev H (cut n (-t))]

lemma opposite_sq :
    size (cadd f n) ^ 2 ≤ m / u.L ^ (0.49:ℝ) + u.L ^ (0.2:ℝ) * leak u δ := by
  let clip' (x : X) := clip x (-scope u) (scope u)
  have hcut : size (cadd (clip' f) (clip' n)) ^ 2 ≤ _ :=
    (size_cadd_clip (scope_pos u).le k.center).trans
      (mul_le_mul_of_nonneg_left k.overlap (by money))
  have hdist := dist_cadd_le f n (clip' f) (clip' n)
  have hsize := size_triangle (cadd f n) (cadd (clip' f) (clip' n))
  money (transparency := .default) only [hdist, hsize, hcut, k.leak_nonneg, k.nonneg,
    k.tail_f, k.tail_n, size_nonneg (cadd f n)]

lemma isom : Isometry (push e : X → X) := Isometry.of_dist_eq fun x y =>
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((k.auto.dist_push_sq x y).trans (one_mul _))

lemma shift_sq :
    dist (push e n : X) n ^ 2 ≤ m / u.L ^ (0.49:ℝ) + u.L ^ (0.2:ℝ) * leak u δ := by
  let y := clip n (-scope u) (scope u)
  have hr := neg_le_self (scope_pos u).le
  have hy : dist (push e y : X) y ^ 2 ≤
      4 * scope u * (2 * leak u δ + m / u.L ^ (0.79:ℝ)) := by
    have he : len (push e y : X) = len y := (k.auto.len_push y).trans (one_mul _)
    refine (dist_sq_cap ?_ (inCap_clip _ hr)).trans ?_
    · unfold y
      rw [k.auto.toPush.push_clip]
      exact inCap_clip _ hr
    rw [d1_eq_of_len_eq he, ← mul_assoc]
    unfold y
    rw [k.auto.toPush.push_clip, gap_clip _ _ hr,
      show (scope u - -scope u) * 2 = 4 * scope u by ring]
    exact mul_le_mul_of_nonneg_left k.displacement (by money)
  money only [k.leak_nonneg, k.nonneg, k.tail_n, hy, shift_compare k.isom n y]

lemma transport (y h : X) (s : size n ^ 2 = size f ^ 2)
    (d : dist y h ^ 2 ≤ size f ^ 2)
    (o : 0 ≤ pair n y) (p : size f ^ 2 ≤ pair f h)
    (small : size h ^ 2 ≤ m * u.L ^ (0.02:ℝ))
    (absorb : dist (push e h : X) h ^ 2 ≤ m / u.L ^ (0.15:ℝ)) :
    dist (push e y : X) y ^ 2 ≤ m / u.L ^ (0.14:ℝ) + u.L * leak u δ := by
  have hd := rebound y f n h s d o p
  have hd' : dist y (cadd h n) ^ 2 ≤
      m / u.L ^ (0.2:ℝ) + u.L ^ (0.8:ℝ) * leak u δ := by
    money only [hd, k.nonneg, k.leak_nonneg, k.opposite_sq, small]
  have hcmp := shift_compare k.isom y (cadd h n)
  rw [k.auto.push_cadd] at hcmp
  money (budget := 500000) only [hcmp, hd', k.shift_sq, k.leak_nonneg, k.nonneg, absorb,
    dist_cadd_le (push e h : X) (push e n) h n]

end Leakage

lemma Leakage.transport_push {Y : Type*} [Flags Y] {c m : ℝ} {r : Obj Y → Obj X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} {y f n : Y}
    (k : Leakage u m (push r f : X) (push r n) e δ)
    (hr : Grade c r) (hop : cadd f n = 0)
    (o : pair n y = 0) (p : pair y f = 0)
    (small : c * size (cadd y f) ^ 2 ≤ m * u.L ^ (0.02:ℝ))
    (absorb : let h : X := push r (cadd y f)
      dist (push e h : X) h ^ 2 ≤ m / u.L ^ (0.15:ℝ)) :
    dist (push e (push r y : X) : X) (push r y) ^ 2 ≤
      m / u.L ^ (0.14:ℝ) + u.L * leak u δ := by
  refine k.transport _ (push r (cadd y f)) ?_ ?_ ?_ ?_ ?_ absorb
  · have h := dist_cadd_left f n
    rw [hop, dist_origin_left] at h
    rw [hr.size_push_sq, hr.size_push_sq, h]
  · refine (hr.toPush.dist_push_sq_le _ _).trans_eq ?_
    rw [dist_comm, dist_cadd_left, hr.size_push_sq]
  · simpa [o] using hr.le_pair_push (Y := X) n y
  · rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm]
    refine le_trans ?_ (hr.le_pair_push _ _)
    rw [hr.size_push_sq, pair_cadd_right, p, zero_add]
  · rwa [hr.size_push_sq]

end OAI.NumberTheory.ShaFiniteness.Activation
