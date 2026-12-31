module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Hear
import OAI.NumberTheory.Langlands.Profile.NormalLSC

/-! # Trimming profiles modulo a.e. to support a thin estimate -/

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

omit [CompactSpace G] in
private lemma invariant {b : Profile G} {k} (hk : b.right k = b) (y) :
    b (y*k⁻¹) = b y :=
  congrArg (fun f : Profile G => f y) hk

variable [TotalKit R] [IntervalAPI]

lemma trim (ab : Step l K w a b) {E : Set (TimeGroup G)}
    (hm : MeasurableSet E) (stable : ∀ z, ∀ k ∈ K, z*k ∈ E ↔ z ∈ E)
    (supp : Within E a b) :
    ∃ c : Profile G, Step l K w a c ∧ ((c-a).toFun =ᵐ[kappa G] (b-a).toFun) ∧
      size t a b = size t a c ∧
      (∀ x M, h.hear x M w a b = h.hear x M w a c) ∧
      (∀ y, (c-a) y ≠ 0 → y ∈ E ∧ (c-a) y = (b-a) y) := by
  let c := a + (b-a).restrict hm
  have eval (y) : y ∈ E ∧ c y = b y ∨ y ∉ E ∧ c y = a y := by
    by_cases hy : y ∈ E
    · left; refine ⟨hy,?_⟩
      rw [show c = _ + _ from rfl, Profile.add_apply, Profile.coe_restrict,
        Set.indicator_of_mem hy, Profile.coe_sub_of_le ab.le, Pi.sub_apply]
      ring
    · right; refine ⟨hy,?_⟩
      simp [c, hy]
  have ae : c.toFun =ᵐ[kappa G] b.toFun := by
    filter_upwards [supp] with y sy
    rcases eval y with ⟨_,e⟩|⟨n,e⟩
    · exact e
    · rw [e]
      apply Eq.symm
      apply sub_eq_zero.mp
      simpa only [Profile.coe_sub_of_le ab.le, Pi.sub_apply] using not_not.mp (mt sy n)
  have ac : a ≤ c := le_self_add
  have cb : c ≤ b := by
    intro y
    rcases eval y with ⟨_,e⟩|⟨_,e⟩
    · exact e.le
    · exact e.trans_le (ab.le y)
  obtain ⟨m,_,_,_,r⟩ := Profile.chart_ae ae l
  have inv k (hk : k ∈ K) : c.right k = c := by
    ext y; rw [Profile.right_apply]
    have st := stable y _ (K.inv_mem hk)
    rcases eval y with ⟨p,e⟩|⟨p,e⟩ <;>
      rcases eval (y*k⁻¹) with ⟨q,e'⟩|⟨q,e'⟩ <;> rw [e',e]
    · exact invariant (ab.hi_inv k hk) y
    · exact (q (st.mpr p)).elim
    · exact (p (st.mp q)).elim
    · exact invariant (ab.lo_inv k hk) y
  have ac' : Step l K w a c :=
    ⟨ac,ab.lo,r.mpr ab.hi,ab.lo_inv,inv,m.trans_lt ab.broad⟩
  have cb' : Step l K w c b :=
    ⟨cb,ac'.hi,ab.hi,inv,ab.hi_inv,ab.broad⟩
  refine ⟨c,ac',?_,by simp only [size,m],fun x M => h.like x M ac' cb' m,?_⟩
  · filter_upwards [ae] with y ey
    rw [Profile.sub_apply, Profile.sub_apply, ey]
  · intro y
    rw [Profile.sub_apply, Profile.sub_apply]
    rcases eval y with ⟨p,e⟩|⟨p,e⟩ <;> simp [p,e]

lemma approx (M : T.H.C) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 1, ∃ k : ℝ, 0 < k ∧
      ∀ {w a b}, Step l K w a b → ∀ z ∈ V, Thin K a b U k z → ∀ x,
        |h.hear x M w a b - size t a b * act z x M| ≤ size t a b * ε := by
  obtain ⟨U,hu,k,hk,H⟩ := h.lamp.thin M ε he
  refine ⟨interior U, interior_mem_nhds.mpr hu,k,hk,?_⟩
  intro w a b ab z hz thin x
  let C : Set (TimeGroup G) := {y | ∃ j ∈ K, y * (z*j)⁻¹ ∈ interior U}
  let E := {y : TimeGroup G | (b-a) y ≤ k} ∩ C
  have hm : MeasurableSet E := by
    refine (measurableSet_le (b-a).measurable measurable_const).inter (IsOpen.measurableSet ?_)
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨j,hj,n⟩
    filter_upwards [((continuous_id'.mul continuous_const).continuousAt (x := y)).preimage_mem_nhds
      (isOpen_interior.mem_nhds n)] with y' hy'
    exact ⟨j,hj,hy'⟩
  have one y i (hi : i ∈ K) : y ∈ E → y*i⁻¹ ∈ E := by
    rintro ⟨(p : (b-a) y ≤ k),j,hj,n⟩
    constructor
    · change (b-a) (y*i⁻¹) ≤ k
      rwa [Profile.sub_apply, invariant (ab.lo_inv i hi), invariant (ab.hi_inv i hi),
        ← Profile.sub_apply]
    · refine ⟨_,K.mul_mem hj (K.inv_mem hi),?_⟩
      rwa [← mul_assoc z, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have st y i (hi : i ∈ K) : y*i ∈ E ↔ y ∈ E :=
    ⟨by simpa only [mul_inv_cancel_right] using one (y*i) i hi,
      by simpa only [inv_inv] using one y _ (K.inv_mem hi)⟩
  obtain ⟨c,ac,_,e,q,v⟩ := h.trim ab hm st thin
  rw [q,e,h.factor x M ac, size, mul_assoc _ _ (act z x M), mul_assoc _ _ ε,
    ← mul_sub, abs_mul, abs_of_pos h.lamp.mult_pos]
  refine mul_le_mul_of_nonneg_left ?_ h.lamp.mult_pos.le
  apply H (h.sight z hz x) (h.card.steps ac)
  constructor
  · intro y hy
    obtain ⟨j,hj,n⟩ := (v y hy).1.2
    exact ⟨_,⟨j,hj,rfl⟩,interior_subset n⟩
  · intro y
    by_cases hy : (c-a) y = 0
    · exact hy.trans_le hk.le
    · exact (v y hy).2.trans_le (v y hy).1.1

end Acoustic

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
