module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Hear
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Acoustic.Trim
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Acoustic.Divide
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Tally

/-! # Integral bound from thin jets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}

namespace Acoustic

open _root_.MeasureTheory TimeGroup
variable {T : HStage R W} {K : Subgroup (TimeGroup G)} {V : Set (TimeGroup G)}
    {act : TimeGroup G → Point T.H → Point T.H}
    (h : Acoustic T l s K V act) {a b c : Profile G} {w : ℝ}

variable [TotalKit R] [IntervalAPI] [Finite K] (M : T.H.C) (x : Point T.H)

private lemma supported (ab : Step l K w a b) (supp : tsupport (b-a) ⊆ V) :
    h.hear x M w a b ≤ tally t a b (fun z => act z x M) := by
  let f : TimeGroup G → ℝ := fun z => act z x M
  have hf : Continuous f := (Point.continuous_apply _).comp (h.cont x)
  have lim : Tendsto (fun ε : ℝ => tally t a b f + size t a b * (ε + ε))
      (𝓝[>] 0) (𝓝 (tally t a b f)) := by
    have e : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((e.add e).const_mul (size t a b)).const_add (tally t a b f))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  apply h.divide ab (fun c d => h.hear x M w c d ≤ tally t c d f + size t c d * (ε + ε))
  · intro a aa
    rw [h.mute x M aa rfl,tally_self]
    simp [size]
  · intro a b c ab bc p q
    rw [tally_split t ab.le bc.le hf, size_split t a b c]
    linarith only [p,q,h.subadd x M ab bc]
  intro z hz
  obtain ⟨U,hu,k,hk,H⟩ := h.approx M ε he
  have lower : {i | f z - ε < f (i*z)} ∈ 𝓝 1 :=
    (hf.comp (continuous_id'.mul continuous_const)).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show f z - ε < f (1*z) by simpa using sub_lt_self (f z) he))
  refine ⟨_, inter_mem hu lower,k,hk,?_⟩
  intro c d cd skein
  have thin : Thin K c d U k z := by
    refine Eventually.of_forall ?_
    intro y hy
    obtain ⟨_,⟨j,hj,rfl⟩,n,_⟩ := skein.1 y hy
    exact ⟨skein.2 y,j,hj,n⟩
  have q : h.hear x M w c d - size t c d * f z ≤ size t c d * ε :=
    (abs_le.mp (H cd z (supp hz) thin x)).2
  have p : size t c d * (f z - ε) ≤ tally t c d f := by
    apply tally_low t h.lamp.mult_pos.le cd.le hf
    intro y hy
    obtain ⟨_,⟨j,hj,rfl⟩,_,n⟩ := skein.1 y hy
    change f z - ε < f (y * (z*j)⁻¹ * z) at n
    rw [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] at n
    exact n.le.trans_eq (congrArg (fun a => a x M) (h.same y _ (K.inv_mem hj)))
  linarith only [p,q]

lemma integral (ab : Step l K w a b) (supp : Within V a b) :
    h.hear x M w a b ≤ tally t a b (fun z => act z x M) := by
  obtain ⟨c,ac,e,_,q,i⟩ := h.trim ab h.closed.measurableSet h.stable supp
  rw [q, ← tally_ae t _ e]
  exact h.supported M x ac (closure_minimal (fun _ hy => (i _ hy).1) h.closed)

include h in
theorem sound : Sound T l s K V act where
  approx M ε he := by
    obtain ⟨U,hu,k,hk,q⟩ := h.approx M ε he
    refine ⟨U,hu,k,hk,?_⟩
    intro w a b ab z hz th x
    rw [h.rank ab]
    exact q ab z hz th x
  approx_arrow {M N} _ f ε he := by
    obtain ⟨U,hu,k,hk,q⟩ := h.approx f.range.quot ε he
    refine ⟨U,hu,k,hk,?_⟩
    intro w a b ab z hz th x
    dsimp only
    rw [h.rank ab,h.arrow x f ab,Point.arrow,Point.apply_bundle,mul_sub,
      sub_sub_sub_cancel_left,abs_sub_comm]
    exact q ab z hz th x
  half M x pos := by
    obtain ⟨U,hu,k,hk,q⟩ := h.approx M _ (half_pos pos)
    refine ⟨U,hu,k,hk,?_⟩
    intro w a b ab th
    have p := (abs_le.mp (q ab 1 h.one th x)).1
    rw [h.here] at p
    rw [h.rank ab]
    change _ ≤ h.hear x M w a b
    linarith only [p]
  integral M {w a b} ab supp x := h.integral M x ab supp
  integral_arrow {M N} _ f {w a b} ab supp x := by
    simp_rw [h.arrow x f ab, Point.arrow, Point.apply_bundle]
    rw [tally_back t ab.le _ ((Point.continuous_apply f.range.quot).comp' (h.cont x))]
    exact sub_le_sub_left (h.integral _ x ab supp) _

end Acoustic

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
