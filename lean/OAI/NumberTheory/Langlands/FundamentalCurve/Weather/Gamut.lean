module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Bearing
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-!
# Gamut
Invariant kernels near a compact subgroup. Spectrum transition principle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open _root_.MeasureTheory WireSys SubRightAct
open scoped Pointwise

variable {K : Subgroup (TimeGroup G)}

include h in
theorem gamut (a : Profile G) (inv : ∀ z ∈ K, a.right z = a)
    {w} (hw : 0 ≤ w) (n : (t.T w).Neutral) :
    (s.D.fix K).mem (X := n.inN) (l.kernel w a) := by
  rw [mem_fix]
  refine ⟨h.kernel_mem a hw n, fun z hz ↦ ?_⟩
  rw [h.kernel_eval a hw n z, inv z hz]

theorem gamut_exists [T2Space G] (c : IsCompact (K : Set (TimeGroup G))) {U}
    (o : IsOpen U) (sub : (K : Set (TimeGroup G)) ⊆ U) :
    ∃ a : Profile G, 0 < a.mass ∧ Function.support a ⊆ U ∧ ∀ z ∈ K, a.right z = a := by
  obtain ⟨u,v,ou,-,unit,vK,h⟩ := generalized_tube_lemma (s := {(1 : TimeGroup G)})
    isCompact_singleton c (o.preimage continuous_mul)
    (by rintro ⟨_, z⟩ ⟨rfl, hz⟩; show 1 * z ∈ U; simpa using sub hz)
  obtain ⟨V,cV,nV,sV⟩ := exists_compact_subset ou (unit rfl)
  let J : Set (TimeGroup G) := V * (K : Set (TimeGroup G))
  have cJ : IsCompact J := cV.mul c
  have nJ : J ∈ 𝓝 1 := mem_of_superset (mem_interior_iff_mem_nhds.mp nV)
    fun x hx ↦ Set.mem_mul.mpr ⟨x,hx,1,K.one_mem,mul_one _⟩
  let A : Profile.Cell G := ⟨J,cJ.measurableSet,cJ.closure⟩
  refine ⟨A.layer 1, ?_, ?_, ?_⟩
  · rw [Profile.Cell.mass_layer _ zero_le_one, mul_one]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ nJ).ne' cJ.measure_lt_top.ne
  · rw [Profile.Cell.coe_layer]
    refine Set.Subset.trans Set.support_indicator_subset ?_
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hz
    exact h (a := (x,y)) ⟨sV hx,vK hy⟩
  · have act (z) (hz : z ∈ K) (x) (hx : x ∈ A) : x*z ∈ A := by
      obtain ⟨x,hx1,y,hy,rfl⟩ := Set.mem_mul.mp hx
      rw [mul_assoc]
      exact Set.mul_mem_mul hx1 (K.mul_mem hy hz)
    intro z hz
    have : A.right z = A := by
      ext x
      rw [Profile.Cell.mem_right]
      exact ⟨fun hx ↦ by simpa using act z hz _ hx, act _ (K.inv_mem hz) x⟩
    rw [← Profile.Cell.layer_right, this]

variable {H : Type} [Group H] [TopologicalSpace H] {E : R.wires.SubRightAct H}

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem bearing (fix : E.sub = s.D.fix K) (src : s.D.Structured)
    (bright : E.Bright) (sep : E.Separated) (c : IsCompact (K : Set (TimeGroup G))) :
    Bearing s E K where
  src := src
  bright := bright
  sep := sep
  le := fix ▸ s.D.fix_le K
  compact := c
  fixed z hz _ _ hp := ((s.D.mem_fix).mp (fix ▸ hp)).2 z hz

variable [T2Space G]

include h

omit [TopologicalSpace H] in
theorem near (fix : E.sub = s.D.fix K) (c : IsCompact (K : Set (TimeGroup G))) :
    Bearing.Near l E K := by
  intro U o sub
  obtain ⟨a,p,supp,i⟩ := gamut_exists c o sub
  refine ⟨a,p,supp,Eventually.frequently ?_⟩
  rw [fix]
  filter_upwards [eventually_ge_atTop 0] with w hw n
  exact h.gamut a i hw n

variable [IntervalAPI] [HaveRestricts] [SecondCountableTopology G]
  [CampBudget] [TotalKit R]

theorem quotient {f : TimeGroup G →* H} (qa : s.D.QuotientAction E f)
    (c : IsCompact (f.ker : Set (TimeGroup G))) (src : s.D.Structured)
    (bright : E.Bright) (sep : E.Separated) :
    s.D.QuotientPoints E f := by
  have d := bearing qa.fix_ker.symm src bright sep c
  exact h.bright.quotient bright qa sep
    fun _ _ e ↦ d.fibers h (h.near qa.fix_ker.symm c) e

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
