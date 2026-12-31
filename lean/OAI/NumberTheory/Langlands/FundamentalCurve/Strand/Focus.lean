module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Springs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Separation

/-! The bounded cell-place law is supported on the closure. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open WireSys.SubRightAct Filter
open scoped Topology

variable [HaveSpectrum] [B.Valid] [T.Valid]

lemma separates {K H : Set L.Pt} (k : IsCompact K) (h : IsCompact H) (d : Disjoint K H)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (A : Bundle L.H) (F : Sb A.obj), 0 < A.rank ∧
      (∀ x ∈ K, (1-ε) * A.rank ≤ x F.quot) ∧
      (∀ y ∈ H, y F.quot ≤ ε * A.rank) := by
  obtain ⟨t,hi,lo⟩ := PointTest.exists_resp
    (h.image Pt.continuous_toPoint) (k.image Pt.continuous_toPoint)
    (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
      have e := Pt.injective (L.structured.maximal x y hxy)
      exact disjoint_left.mp d hx (e ▸ hy)) ε he
  refine ⟨t.tgt,t.f.range,t.pos.trans_eq t.tgt.rank_eq_rk.symm,?_,?_⟩
  · intro x hx
    rw [t.quot,t.tgt.rank_eq_rk]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (lo x ⟨_,hx,rfl⟩) _) t.pos.le
  · intro y hy
    rw [t.quot,t.tgt.rank_eq_rk]
    refine mul_le_mul_of_nonneg_right ?_ t.pos.le
    linarith [hi y ⟨_,hy,rfl⟩]

lemma Bounded.focus [SlopeTensor B.R] {V : Set L.Pt} {v : B.R.Place}
    (h : Bounded V v) (c : Cell V) (D : Lens L v) (e : v.Eval) :
    D.f e ∈ closure V := by
  by_contra he
  obtain ⟨K,k,n,sub⟩ := exists_compact_subset
    (isClosed_closure.isOpen_compl.preimage D.cont)
    (show e ∈ D.f ⁻¹' (closure V)ᶜ from he)
  have m : 0 < v.rawLaw.real K := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    exact ((isOpen_interior.measure_pos v.rawLaw ⟨e,n⟩).trans_le
      (measure_mono interior_subset)).ne'
  have aux (ε : ℝ) (he : 0 < ε) : (1-ε) * v.rawLaw.real K ≤ ε * v.weight := by
    obtain ⟨A,F,b,hi,lo⟩ := separates (k.image D.cont) c.compact_closure
      (disjoint_left.mpr (by rintro _ ⟨_,hz,rfl⟩; exact sub hz)) he
    have i : Integrable (fun z => D.f z F.quot) v.rawLaw :=
      ((Pt.continuous_apply _).comp D.cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have low := (setIntegral_ge_of_const_le_real k.measurableSet (measure_ne_top _ _)
      (fun _ hz => hi _ ⟨_,hz,rfl⟩) i.integrableOn).trans
      (setIntegral_le_integral i (.of_forall fun z => (D.f z).toPoint.nonneg _))
    simp_rw [D.read] at low
    have high := le_of_tendsto (v.shrink ((realizer L).c F.quot))
      (b := ε * v.weight * A.rank) (by
        filter_upwards [self_mem_nhdsWithin] with s hs using
          (div_le_iff₀ (show 0 < s from hs)).mpr
            ((h _ _ lo s hs).trans_eq (by ring)))
    exact (mul_le_mul_iff_left₀ b).mp ((Eq.trans_le (by ring) low).trans high)
  have tend : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [m.not_ge] using le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (1:ℝ))).sub tend).mul_const _)
    (tend.mul_const _) (mem_of_superset self_mem_nhdsWithin aux)
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
