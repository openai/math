module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Pole
public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Raw.RawRead
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.FlowProof
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Extracting the raw axis -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN Raw

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
  {L : I → LMS C} {base : I} {q : Signals n L base}

structure Pre (b : Beacon q) where
  E : Engine n (heads L base)
  read : Read q E
  D : Axis E.stage
  ray (p A) {t} (ht : 0 ≤ t) :
    E.r p (dilate t (D A)) = b.trace A (slot base p) t

namespace Pre

lemma exists_pre [SyncHull] [HaveMax.{0,0}] [TitsTheory.{0}] [JTheory.{0}]
    (b : Beacon q) (hn : ∀ i, 0 < n i) : Nonempty (Pre b) := by
  obtain ⟨E, read⟩ := exists_read hn q
  choose d free ray using fun A => read (b.cap A)
  refine ⟨E, read, ⟨⟨d, ?_, ?_, ?_⟩, ?_, ?_⟩, fun p A _ ht => ray A p _ ht⟩
  · intro A B e
    change E.G.act e (d A) = d B
    refine E.ext fun t ht => ?_
    rw [← E.G.act_dilate, Solar.map_act, ray A _ _ ht, ray B _ _ ht]
    exact b.act e _ ht
  · intro A B h
    change d h.sum = E.G.sum h _ _
    refine E.ext fun t ht => ?_
    rw [← E.G.sum_dilate, Solar.map_sum, ray _ _ _ ht, ray _ _ _ ht, ray _ _ _ ht]
    exact b.sum h _ ht
  · intro A B
    change d (A*B) = E.G.mul _ _
    refine E.ext fun t ht => ?_
    rw [← E.G.mul_dilate, Solar.map_mul, ray _ _ _ ht, ray _ _ _ ht, ray _ _ _ ht]
    exact b.mul _ _ _ ht
  · intro A
    change E.G.Centered (d A)
    have one := ray A .gen _ zero_le_one
    rw [one_dilate] at one
    rw [E.G.centered_iff_rk, ← (E.r .gen).laws.rank, one]
    exact b.zero _
  · intro A
    exact (E.neutral.nonpos _).antisymm (by simpa using EReal.neg_le.mpr (free A))

variable {b : Beacon q} (P : Pre b) {A : Row C}

lemma fix {B R} (e : (A * B).Iso R) (f : R.Iso R)
    (h : Fix (L base) e f (b.trace A base)) :
    Fix P.E.G e f (fun t => dilate t (P.D A)) := by
  refine P.E.fix e f _ _ ?_ h
  intro s t hs ht
  rw [dilate_dilate _ hs ht]
  exact P.ray _ _ (mul_nonneg hs ht)

lemma trace (i : I) (A) {t} (ht : 0 ≤ t) :
    P.E.r (.loc i) (dilate t (P.D A)) = b.trace A i t :=
  P.ray _ _ ht

include P in
lemma centered (i : I) (A) {t} (ht : 0 ≤ t) : (L i).Centered (b.trace A i t) := by
  rw [← P.trace i A ht]
  exact ((P.E.r (.loc i)).centered_iff _).mpr ((P.D.centered A).dilate t)

lemma norm (i : I) (A) : dist (b.trace A i 1) 0 = dist (P.D A) 0 := by
  rw [← P.trace i A zero_le_one, one_dilate]
  exact (P.E.r (.loc i)).dist_zero _

variable [JTheory.{0}]

lemma flow (i) (x : L i A) {t} (ht : 0 ≤ t) :
    b.flow i x t = P.D.heat (.loc i) x t := by
  unfold Beacon.flow
  refine Filter.Tendsto.limUnder_eq ?_
  refine ((P.E.r (.loc i)).arr (P.D A) x t).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with s hs
  rw [max_eq_left ht, P.trace _ _ hs]

lemma lift [HaveHeight.{0,0}] {x : Trace L A} {c : ℝ} (hx : q.cap x c)
    (flat : b.Flat x) (hz : rk (x base 1) = 0) :
    ∃ z : P.E.stage.G A, P.E.stage.ht.h z ≤ c ∧
      P.E.stage.G.Centered z ∧ P.D.Flat z ∧
      ∀ i t, 0 ≤ t → P.E.stage.R i (dilate t z) = x i t := by
  obtain ⟨z, low, read⟩ := P.read hx
  refine ⟨z, low, ?_, P.D.flat_of_homogeneous low ?_, fun i => read (.loc i)⟩
  · change P.E.G.Centered z
    have one := read .gen _ zero_le_one
    rw [one_dilate] at one
    rw [P.E.G.centered_iff_rk, ← (P.E.r .gen).laws.rank, one]
    exact hz
  · intro i s t r hs ht hr
    change dist (P.E.r (.loc i) (dilate (r*s) z))
        (P.E.r (.loc i) (dilate (r*t) (P.D A))) =
      r * dist (P.E.r (.loc i) (dilate s z)) (P.E.r (.loc i) (dilate t (P.D A)))
    rw [read _ _ (mul_nonneg hr hs), read _ _ hs, P.trace _ _ (mul_nonneg hr ht), P.trace _ _ ht]
    exact flat i hs ht hr

end Pre
end OAI.NumberTheory.Langlands.LMS.ScreenProof
