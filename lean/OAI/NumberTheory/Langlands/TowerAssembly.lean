module

public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.QuotientSeparation
public import OAI.NumberTheory.Langlands.Inflation
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.ModeIrred

/-!
# Exhaustion of a tower by Lie levels
-/

public section

namespace OAI.NumberTheory.Langlands.HilbRep

open Function Module TopologicalSpace
open scoped ENNReal InnerProductSpace

universe u

variable {K : Type u} [Group K] [TopologicalSpace K]

variable {H : HilbRep (TimeGroup K)}

/-- Coherence, density, and fixed multiplicities at finite levels. -/
structure ProLie
    (V : (q : LieQuotient K) → HilbRep (TimeGroup q.G))
    (i : (q : LieQuotient K) → V q →ₗᵢ[ℂ] H)
    (forecast : TimeMode K → ℝ≥0∞) : Prop where
  unitary : H.Unitary
  stages q : (V q).Unitary
  maps q : LevelMap q.proj (i q)
  mono : Monotone fun q => (i q).toLinearMap.range
  dense : Dense { x | ∃ q, x ∈ (i q).toLinearMap.range }
  realized q : ∃ d : (V q).TimeDecomp, ∀ p,
    (d.mult p : ℝ≥0∞) = forecast (p.inflate q.proj q.proj_surjective)

namespace ProLie

variable {V : (q : LieQuotient K) → HilbRep (TimeGroup q.G)}
  {i : (q : LieQuotient K) → V q →ₗᵢ[ℂ] H} {a : TimeMode K → ℝ≥0∞}
  (h : ProLie V i a) (q : LieQuotient K)

include h

lemma closure (P : H → Prop) (hc : IsClosed {x | P x})
    (hp : ∀ q x, x ∈ (i q).toLinearMap.range → P x) (x : H) : P x :=
  closure_minimal (by rintro x ⟨q, hx⟩; exact hp q x hx) hc (h.dense x)

theorem denseModes : H.DenseModes := by
  intro x
  apply h.closure (fun x => x ∈ (⨆ p, H.mode p).topologicalClosure)
    (Submodule.isClosed_topologicalClosure _)
  intro q
  obtain ⟨d, _⟩ := h.realized q
  exact fun _ h' => (h.maps q).range_le q.proj_surjective d.denseModes h'

theorem separable (hv : ∀ q, SeparableSpace (V q))
    {ι : Type*} [Countable ι] (l : ι → LieQuotient K) (hl : ∀ q, ∃ j, q ≤ l j) :
    SeparableSpace H := by
  have hs : IsSeparable (⋃ j, Set.range (i (l j))) :=
    .iUnion fun j => isSeparable_range (i (l j)).continuous
  suffices hd : Dense (⋃ j, Set.range (i (l j))) by
    exact isSeparable_univ_iff.mp (hd.closure_eq ▸ hs.closure)
  refine h.dense.mono ?_
  rintro x ⟨q, hx⟩
  obtain ⟨j, hj⟩ := hl q
  exact Set.mem_iUnion.mpr ⟨j, h.mono hj hx⟩

lemma finiteDimensional_level (p : TimeMode q.G) : FiniteDimensional ℂ ((V q).mode p) :=
  (h.realized q).choose.finiteDimensional_mode (h.stages q) p

lemma finrank_level (p : TimeMode q.G) :
    (finrank ℂ ((V q).mode p) : ℝ≥0∞) =
      a (p.inflate q.proj q.proj_surjective) * p.dim := by
  obtain ⟨d, hd⟩ := h.realized q
  rw [d.finrank_mode (h.stages _), Nat.cast_mul, hd]

variable [IsTopologicalGroup K] [CompactSpace K]

omit h in
lemma inflates (p : TimeMode K) :
    ∃ q : LieQuotient K, ∃ r, p = TimeMode.inflate q.proj q.proj_surjective r := by
  let q := p.1.urep.lieQuotient
  have hr (k) (hk : q.proj k = 1) : p.1.ρ k = 1 := by
    have hk' := (q.proj_eq_one k).mp hk
    dsimp [q] at hk'
    rw [URep.kernel_lieQuotient] at hk'
    exact hk'
  obtain ⟨r, e⟩ := p.exists_inflate_of_ker _ q.proj_surjective hr
  exact ⟨q, r, e.symm⟩

theorem mode_eq (p : TimeMode q.G) :
    H.mode (p.inflate q.proj q.proj_surjective) =
      ((V q).mode p).map (i q).toLinearMap := by
  let S := ((V q).mode p).map (i q).toLinearMap
  have hm := (h.maps q).map_mode q.proj_surjective p
  have := h.finiteDimensional_level q p
  refine le_antisymm (fun x hx => ?_) hm
  let w := x - S.starProjection x
  have hy : S.starProjection x ∈ S := (S.orthogonalProjectionOnto x).property
  suffices e : w = 0 from (sub_eq_zero.mp e).symm ▸ hy
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  refine h.closure (fun y => ⟪y, w⟫_ℂ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_ w
  intro r v hv
  let t := q ⊔ r
  obtain ⟨d, hd⟩ := h.realized t
  refine (h.maps t).orth_range t.proj_surjective d h.unitary (h.stages t) _ S hm
    (LinearMap.map_le_range.trans (h.mono le_sup_left)) ?_ w
    ((H.mode _).sub_mem hx (hm hy)) (Submodule.sub_starProjection_mem_orthogonal x)
    v (h.mono le_sup_right hv)
  intro b hb
  dsimp only [S]
  rw [← (((V q).mode p).equivMapOfInjective _ (i q).injective).finrank_eq]
  apply Nat.cast_injective (R := ℝ≥0∞)
  have eq : p.dim = b.dim := by
    rw [← p.dim_inflate q.proj q.proj_surjective, hb, b.dim_inflate]
  rw [h.finrank_level, h.finrank_level, eq, hb]

theorem timeDecomp : Nonempty H.TimeDecomp := by
  refine h.unitary.timeDecomp h.denseModes (fun p => ?_)
  obtain ⟨q, p, rfl⟩ := inflates p
  have := h.finiteDimensional_level q p
  rw [h.mode_eq]
  infer_instance

theorem mult (d : H.TimeDecomp) (p : TimeMode K) :
    (d.mult p : ℝ≥0∞) = a p := by
  obtain ⟨q, p, rfl⟩ := inflates p
  refine (ENNReal.mul_left_inj
    (show (p.dim : ℝ≥0∞) ≠ 0 by exact_mod_cast p.dim_pos.ne') (by simp)).mp ?_
  rw [← h.finrank_level, (((V q).mode p).equivMapOfInjective _ (i q).injective).finrank_eq,
    ← h.mode_eq, d.finrank_mode h.unitary, TimeMode.dim_inflate, Nat.cast_mul]

theorem fixed (x : H) :
    x ∈ Set.range (i q) ↔ ∀ k, q.proj k = 1 → H.ρ (1, k) x = x := by
  apply (h.maps q).fixed q.proj_surjective h.timeDecomp.some h.unitary
  intro p
  rw [h.mode_eq]
  exact LinearMap.map_le_range

end ProLie
end OAI.NumberTheory.Langlands.HilbRep

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED

theorem CoherentHeight.spectrum [Division] [HaveWave] [HaveMotionSpectrum]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (h : T.CoherentHeight) : T.HeightSpectrum := by
  let V (q : LieQuotient T.K) := (T.motion q).heightRep B.heightScalar true
  have mv (q : LieQuotient T.K) := (Valid.level q).motionSpectrum true
  have hr (q : LieQuotient T.K) : Wave.Realizes (V q) := (mv q).realizes
  let i (q : LieQuotient T.K) : V q →ₗᵢ[ℂ] T.heightRep :=
    ⟨Submodule.inclusion (h.mono (Level.lie q).le_full), fun _ => rfl⟩
  have hi (q : LieQuotient T.K) (x : T.height) :
      x ∈ Set.range (i q) ↔ x.val ∈ (Level.lie q).height :=
    ⟨by rintro ⟨x, rfl⟩; exact x.property, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
  have hp : HilbRep.ProLie V i (fun p => Wave.freq p.1 {p.2}) := by
    refine ⟨T.unitary_heightRep, fun q => (T.motion q).unitary_heightRep _ _, ?_, ?_, ?_, ?_⟩
    · intro q z x
      exact Subtype.ext (h.intertwine (Level.lie q).le_full z x (i q x) rfl).symm
    · intro q r hqr x hx
      exact (hi r x).mpr (h.mono (Level.lie_le_lie.mpr hqr) ((hi q x).mp hx))
    · exact h.dense.mono (by rintro x ⟨q, hx⟩; exact ⟨q, (hi q x).mpr hx⟩)
    · intro q
      refine ⟨Wave.decomp _, fun p => ?_⟩
      rw [← Wave.freq_eq_mult, (push q).freq_eq
        (p.inflate q.proj q.proj_surjective).1 p.1 (p.1.char_comp q.proj q.proj_surjective)]
      rfl
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rintro (q|_)
    · exact hr q
    · obtain ⟨d⟩ := hp.timeDecomp
      exact ⟨hp.unitary, d, fun p => (hp.mult d p).symm⟩
  · rintro (q|_)
    · exact (mv q).separable
    · obtain ⟨l, _, hl⟩ := LieQuotient.exists_cofinal T.K
      exact hp.separable (fun q => (mv q).separable) l hl
  · rintro (q|_) v
    · rw [← hi, hp.fixed]
      simp only [q.proj_eq_one]; rfl
    · refine ⟨fun _ k hk => ?_, fun _ => v.property⟩
      rw [show ((1, k) : T.Z) = 1 from Prod.ext rfl hk, map_one]
      rfl
  · rintro (q|_)
    · exact (mv q).quaternion
    · apply Renewal.SkewOp.of_dense
      intro S hc hg
      apply top_unique
      intro x _
      refine hp.closure (fun x => x ∈ S) hc ?_ x
      rintro q _ ⟨x, rfl⟩
      obtain ⟨Q, hQ, Qρ⟩ := (mv q).quaternion
      obtain ⟨nm, y, hy, hz⟩ := hQ.good Qρ x
      change i q x ∈ S
      apply hg
      refine ⟨nm, i q y, hy, fun z => ?_⟩
      rw [← hp.maps, ← hp.maps]
      exact hz _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
