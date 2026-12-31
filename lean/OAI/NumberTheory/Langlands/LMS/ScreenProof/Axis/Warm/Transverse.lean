module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Engine
public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.PathWarm
import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Warm.TicketFare
import OAI.NumberTheory.Langlands.LMS.Solar.FlowProof
import OAI.NumberTheory.Langlands.LMS.TestGeometry
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Ray

/-! # Building the transverse engine -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Warm

open EN _root_.Filter

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
  {S : Stage C n} {D : Axis S} {W : D.Warm}

/-- The engine reads the new axial rays, and transports rays of finite degree
(with the sector condition) to the new heads. -/
structure Reads (W : D.Warm) (E : Engine n W.L) : Prop where
  pole (A) (t : ℝ) : ∃ z : E.G A, E.ht.d z = 0 ∧
    ∀ (p) {s}, 0 ≤ s → E.r p (dilate s z) = W.path p A (s*t)
  carry {A} {x : S.G A} (center : S.G.Centered x) (flat : D.Flat x)
      {c : ℝ} (low : S.ht.h x ≤ c) :
    ∃ z : E.G A, E.ht.h z ≤ c ∧
      ∀ (p) {s}, 0 ≤ s → E.r p (dilate s z) = W.w p (S.sun p (dilate s x)) 0

variable {T : Fleet W.L} {A B : Row C}

private def Ready (y : T.Token A) (c : ℝ) :=
  ∀ᶠ r in atTop, ∃ x, S.ht.h x ≤ c ∧ Ticket x r y

variable [JTheory.{0}]

private lemma Ready.mul {y : T.Token A} {z : T.Token B} {c d}
    (hy : Ready y c) (hz : Ready z d) :
    Ready (fun p => (T p).space.mul (y p) (z p)) (c+d) := by
  filter_upwards [hy, hz] with r hr hs
  obtain ⟨x, hx, t⟩ := hr
  obtain ⟨w, hw, u⟩ := hs
  refine ⟨S.G.mul x w, ?_, ⟨?_, ?_⟩⟩
  · rw [Height.h, EReal.neg_le, ← EReal.coe_neg, neg_add, EReal.coe_add,
      EReal.coe_neg, EReal.coe_neg]
    refine (add_le_add (EReal.neg_le.mpr hx) (EReal.neg_le.mpr hw)).trans ?_
    simpa [S.neutral.top_zero] using S.ht.le_d_mul x w
  · intro p s a hs ha
    rw [D.mul, ← S.G.mul_dilate, ← S.G.mul_dilate, Solar.map_mul, Solar.map_mul,
      (S.sun p).flowLaws.mul, (S.sun p).flowLaws.mul,
      t.comm p hs ha, u.comm p hs ha]
  · intro p s hs
    rw [← LMS.mul_dilate, Solar.map_mul, t.rides p hs, u.rides p hs,
      ← S.G.mul_dilate, Solar.map_mul, W.mul]

variable [HaveHeight.{0,0}]

private lemma ready_flat {y : T.Token A} {x : S.G A}
    (flat : D.Flat x) {c : ℝ} (low : S.ht.h x ≤ c)
    (matches_ : ∀ p s, 0 ≤ s →
      (T p).solar (dilate s (y p)) = W.w p (S.sun p (dilate s x)) 0) :
    Ready y c := by
  filter_upwards [eventually_ge_atTop 0] with r hr
  refine ⟨coneAdd x (dilate r (D A)), ?_, flat.shift hr, fun p s hs => ?_⟩
  · rw [Height.h, EReal.neg_le]
    refine le_trans ?_ (S.ht.laws.add_le ..)
    rw [d_dilate (D.d A) hr, add_zero]
    exact EReal.neg_le.mpr low
  · rw [matches_ p s hs, flat.heat p hs hr]
    have g := W.heat p (S.sun p (dilate s x)) (-(r*s)) (mul_nonneg hr hs)
    rw [add_neg_cancel] at g
    exact g.symm

private lemma ready_path (t : ℝ) {y : T.Token A}
    (matches_ : ∀ p s, 0 ≤ s → (T p).solar (dilate s (y p)) = W.path p A (s*t)) :
    Ready y 0 := by
  filter_upwards [eventually_ge_atTop (-t)] with r hr
  have z := neg_le_iff_add_nonneg.mp hr
  have ok := d_dilate (D.d A) z
  refine ⟨_, ?_, (D.flat_zero ok).comm, fun p s hs => ?_⟩
  · simp [Height.h, ok]
  · rw [matches_ p s hs, dilate_dilate _ hs z, ← base_heat, W.heat _ _ _ (mul_nonneg hs z)]
    unfold path
    congr 1
    ring

private def deck (T : Fleet W.L) : T.Deck n where
  cap y c := Ready y c ∧ ∀ p, (T p).space.Centered (shift (y p) (-rk (y p)))
  pure := W.pure
  pos := S.pos
  budget h := by
    obtain ⟨r, x, low, t⟩ := h.1.exists
    exact t.budget low
  det h := h.2
  mul h k := by
    refine ⟨h.1.mul k.1, fun p => ?_⟩
    rw [LMS.rk_mul, neg_add, ← LMS.shift_mul_shift]
    exact (h.2 p).mul (k.2 p)
  split m := by
    have free := S.ht.laws.split S.neutral (m.split _)
    refine ⟨ready_flat (D.flat_zero free) (by simp [Height.h,free]) ?_, fun p => ?_⟩
    · intro p s hs
      rw [m.dilate_eval _ hs, Test.path, Solar.map_test,
        m.dilate_eval _ hs, Test.path, Solar.map_test, W.test]
    · apply ((m.split _).shift _).centered
      simp [rk_shift]

omit [HaveHeight] in
private lemma warm_ray {x : S.G A} (flat : D.Flat x) (p) :
    IsGeoRay (fun s => W.w p (S.sun p (dilate s x)) 0) := by
  apply IsGeoRay.of_dist (dist x 0)
  intro s t hs ht
  refine tendsto_nhds_unique (W.dist_w ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [add_zero]
  unfold Axis.heat
  rw [← flat.comm p hs hr, ← flat.comm p ht hr, Solar.flow, Solar.flow,
    Tits.dist_ray _ _ hs ht, (S.sun p).laws.dir_norm]

private lemma qualify (f : ∀ p, ℝ → W.L p A) (c : ℝ)
    (ray : ∀ p, IsGeoRay (f p)) (z : ∀ p, f p 0 = 0)
    (center : ∀ p, (W.L p).Centered (f p 1))
    (ready : ∀ y : T.Token A,
      (∀ p s, 0 ≤ s → (T p).solar (dilate s (y p)) = f p s) → Ready y c) :
    ∃ y : T.Token A, (deck T).cap y c ∧
      ∀ p s, 0 ≤ s → (T p).solar (dilate s (y p)) = f p s := by
  choose y hy using fun p => to_sky (T p) (z p) (ray p)
  refine ⟨y, ⟨ready y hy, fun p => ?_⟩, hy⟩
  have one := hy p 1 zero_le_one
  rw [one_dilate] at one
  have det := ((T p).solar.centered_iff (y p)).mp (one.symm ▸ center p)
  simpa [det.rk_eq]

theorem transverse [TitsTheory.{0}] [SyncHull] [HaveMax.{0,0}] (W : D.Warm) :
    ∃ E : Engine n W.L, W.Reads E := by
  obtain ⟨T⟩ := exists_fleet W.L
  obtain ⟨E, take⟩ := (deck T).run
  refine ⟨E, ⟨?_, ?_⟩⟩
  · intro A t
    have ray (p) : IsGeoRay (fun s => W.path p A (s*t)) := by
      apply IsGeoRay.of_dist (|t| * dist (D A) 0)
      intro s u hs hu
      unfold path
      rw [W.dist_line, ← sub_mul, abs_mul, mul_assoc]
    obtain ⟨y, hy, eq⟩ := qualify (T := T) _ 0 ray
      (by simp [W.path_zero]) (fun p => W.path_centered ..)
      (fun _ => ready_path t)
    obtain ⟨z, hz, read⟩ := take hy
    refine ⟨z, (E.neutral.nonpos _).antisymm ?_, fun p s hs => (read p s).trans (eq p s hs)⟩
    simpa using EReal.neg_le.mpr hz
  · intro A x center flat c low
    have zero (p) : S.sun p (dilate 0 x) = 0 := by
      rw [← dist_eq_zero, Solar.dist_zero, zero_dilate, dist_self]
    obtain ⟨y, hy, eq⟩ := qualify (T := T) _ c (warm_ray (W := W) flat)
      (by simp only [zero, W.zero, implies_true])
      (fun p => W.centered p (((S.sun p).centered_iff _).mpr (center.dilate _)) _)
      (fun _ => ready_flat flat low)
    obtain ⟨z, hz, read⟩ := take hy
    exact ⟨z, hz, fun p s hs => (read p s).trans (eq p s hs)⟩

end OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Warm
