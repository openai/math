module

public import OAI.NumberTheory.Langlands.Rack.Panel
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Marked families and interpolation

Paper 1 calculus:interpolation. Rather than the delicate finite-segment
approximation, use transfer. The squared-distance gap of two marked inputs
controls the squared transfer error after interpolation. Apply also with a
passive factor (using `Panel.mem`) to obtain marking theorems.

As the metric and tensor isometry statements suffice, no purity,
centering, or evaluated assumptions are needed here.
-/

public section

namespace OAI.NumberTheory.Langlands

universe u v

variable {Ω : Type v} {J : JensenTest Ω} {t : Ω → ℝ}

section Metric

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X]

lemma dist_interp_le_max' (x y z : X) (t : ℝ) :
    dist (interp x y t) z ≤ max (dist x z) (dist y z) := by
  rw [← interp_clamp]
  generalize h : max 0 (min t 1) = s
  have hs : 0 ≤ s := h ▸ le_max_left ..
  have hs' : s ≤ 1 := h ▸ max_le zero_le_one (min_le_right ..)
  refine (dist_interp_le x y z hs hs').trans ?_
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hs'))
    (mul_le_mul_of_nonneg_left (le_max_right ..) hs)).trans_eq (by ring)

lemma HasBound.interp {x y : Ω → X} (hx : HasBound x) (hy : HasBound y) (t : Ω → ℝ) :
    HasBound (fun s => interp (x s) (y s) (t s)) := by
  obtain ⟨M,hM⟩ := (hy.dist hx).upper
  refine hx.of_dist (.of_le (fun _ => dist_nonneg) (b := M) fun s => ?_)
  exact (dist_interp_le_max' ..).trans
    (max_le (by rw [dist_self]; exact dist_nonneg.trans (hM s)) (hM s))

end Metric

namespace Rack

namespace Transfer

variable {X : Type u} [MetricSpace X] [CAT0 X] [Lattice X] [Ranked X] [BT X] [BTMetric X]
  [TransferAPI.{u,v}] (T : Transfer J X) {x y : Ω → X}

private lemma interp_leg (bx : HasBound x) (by' : HasBound y)
    (ht : t ∈ J.h) (ht01 : ∀ s, t s ∈ Set.Icc 0 1) :
    dist (T x) (T (fun s => interp (x s) (y s) (t s))) ^ 2 ≤
      t J.center * J.source (fun s => t s * dist (x s) (y s) ^ 2) := by
  let z s := interp (x s) (y s) (t s)
  have bz : HasBound z := bx.interp by' t
  have d s : dist (x s) (z s) = t s * dist (x s) (y s) :=
    (dist_comm ..).trans (dist_interp_left _ _ (ht01 s).1 (ht01 s).2)
  obtain ⟨M,hM⟩ := (bx.dist by').upper
  have l s : dist (x s) (z s) ≤ M * t s := by
    rw [d s, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM s) (ht01 s).1
  rcases (ht01 J.center).1.eq_or_lt with h|h
  · have q : (fun s => M * t s) ∈ J.h := J.h.smul_mem M ht
    have p := T.law.dist_le bx bz q l
    rw [← h, mul_zero, dist_le_zero] at p
    change dist (T x) (T z) ^ 2 ≤ _
    rw [p, dist_self, ← h, zero_mul]; simp
  have hs : J.Scale t := ⟨ht,h,fun s => (ht01 s).1,fun s => (ht01 s).2⟩
  refine (T.law.dist_sq_weighted bx bz hs l).trans_eq
    (congrArg (_ * ·) (J.source.congr fun s => ?_))
  rw [d s]
  by_cases e : t s = 0
  · simp [e]
  · field_simp

lemma interp_estimate (bx : HasBound x) (by' : HasBound y)
    (ht : t ∈ J.h) (ht01 : ∀ s, t s ∈ Set.Icc 0 1) :
    dist (T (fun s => interp (x s) (y s) (t s)))
      (interp (T x) (T y) (t J.center)) ^ 2 ≤
      t J.center * (1 - t J.center) *
        (J.source (fun s => dist (x s) (y s) ^ 2) - dist (T x) (T y) ^ 2) := by
  have h' : (fun s => 1 - t s) ∈ J.h := J.h.sub_mem (J.const_mem 1) ht
  have b := T.interp_leg by' bx h' (fun s =>
    ⟨sub_nonneg.mpr (ht01 s).2, sub_le_self _ (ht01 s).1⟩)
  simp only [interp_one_sub, dist_comm (y _) (x _), sub_mul, one_mul, Mean.sub] at b
  obtain ⟨lo,hi⟩ := ht01 J.center
  rw [dist_comm]
  refine (dist_interp_sq_le _ _ _ lo hi).trans ?_
  refine (sub_le_sub_right (add_le_add
    (mul_le_mul_of_nonneg_left (T.interp_leg bx by' ht ht01) (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left b lo)) _).trans_eq ?_
  ring

lemma interp_eq (bx : HasBound x) (by' : HasBound y)
    (hx : T x = x J.center) (hy : T y = y J.center)
    (ht : t ∈ J.h) (ht01 : ∀ s, t s ∈ Set.Icc 0 1)
    (hd : J.source (fun s => dist (x s) (y s) ^ 2) =
      dist (x J.center) (y J.center) ^ 2) :
    T (fun s => interp (x s) (y s) (t s)) =
      interp (x J.center) (y J.center) (t J.center) := by
  have h := T.interp_estimate bx by' ht ht01
  rw [hx, hy, hd, sub_self, mul_zero] at h
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

end Transfer

variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {g : Gens S Ω} {x y z : Ω → S A}
  [NatTransferWorks.{u,v}] [TransferAPI.{u,v}]

namespace Mark

open Langlands

lemma dist_sq (hx : Mark J S g x) (hy : Mark J S g y) (hg : Joint J S g) :
    dist (x J.center) (y J.center) ^ 2 ≤ J.source (fun s => dist (x s) (y s) ^ 2) := by
  obtain ⟨P,h⟩ := hg.panel
  rw [← P.sends_of_mem (hx.panel P h), ← P.sends_of_mem (hy.panel P h)]
  exact (P.T.map A).law.dist_sq_le (hx.bounded hg) (hy.bounded hg)

/-- If squared distance passes and the interpolation parameter is allowed. -/
lemma interp (hx : Mark J S g x) (hy : Mark J S g y)
    (ht : t ∈ J.h) (ht01 : ∀ s, t s ∈ Set.Icc 0 1)
    (hd : J.source (fun s => dist (x s) (y s) ^ 2) =
      dist (x J.center) (y J.center) ^ 2) :
    Mark J S g (fun s => interp (x s) (y s) (t s)) := by
  refine mark_of_panel fun P hg => ?_
  have hm := hx.panel P hg
  have hn := hy.panel P hg
  refine P.mem ((P.bounded hm).interp (P.bounded hn) t) (fun {B w} hw => ?_)
  have a := (P.face_of_mem hm).check hw
  have b := (P.face_of_mem hn).check hw
  have eq s : S.mul (Langlands.interp (x s) (y s) (t s)) (w s) =
      Langlands.interp (S.mul (x s) (w s)) (S.mul (y s) (w s)) (t s) :=
    (S.isometry_mul_left A _).interp ..
  simp only [eq]
  exact (P.T.map _).interp_eq a.bounded b.bounded a.eq b.eq ht ht01
    (by simpa only [S.dist_mul_left] using hd)

variable {o : Ω → S A} {d : ℝ}

lemma busemann (hx : Mark J S g x) (ξ : Ω → Tits (S A))
    (hd : ∀ s, dist (ξ s) 0 = d)
    (ho : ∀ t, 0 ≤ t → Mark J S g (fun s => (ξ s).ray (o s) t))
    (hg : Joint J S g) :
    (ξ J.center).busemann (o J.center) (x J.center) ≤
      J.source (fun s => (ξ s).busemann (o s) (x s)) := by
  obtain ⟨P,h⟩ := hg.panel
  have bo : HasBound o := by simpa only [Tits.ray_zero] using (ho 0 le_rfl).bounded hg
  obtain ⟨M,hM⟩ := ((hx.bounded hg).dist bo).upper
  have m : ∀ s, dist (x s) (o s) ≤ M * (1 : Ω → ℝ) s := by simpa using hM
  have u t ht := P.sends_of_mem ((ho t ht).panel P h)
  have k := (P.T.map A).law.heat_estimate J.scale_one ξ hd bo m
    (fun t ht => by simpa using u t ht) (P.sends_of_mem (hx.panel P h)) zero_le_one
  have k := (sq_nonneg _).trans k
  simp only [Pi.one_apply, mul_one] at k
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right k (by norm_num))

lemma busemann_const (hx : Mark J S g x) (ξ : Tits (S A)) (o : S A)
    (hg : Joint J S g) :
    ξ.busemann o (x J.center) ≤ J.source (fun s => ξ.busemann o (x s)) :=
  hx.busemann (o := fun _ => o) (fun _ => ξ) (fun _ => rfl)
    (fun _ _ => .const _) hg

end Mark

end Rack
end OAI.NumberTheory.Langlands
