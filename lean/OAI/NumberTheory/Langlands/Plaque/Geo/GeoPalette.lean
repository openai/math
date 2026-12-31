module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import OAI.NumberTheory.Langlands.MaskBounds
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A bounded palette of footprints

In a fixed compact-open level, choose footprints disjointly covering almost
all of a given plaque. The number of footprints is bounded independently
of the loss tolerance.

We use finite orbit representatives for the bases. Around each point we
can use a footprint on one of these bases with unambiguous readings.
By compact induction, we can cover a compact target using one footprint
per base: cut out overlaps and unite footprints sharing a base. Finally
shrink the masks to be compact, retaining near-full coverage.
-/

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open Topology.Langlands

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]

variable [TopologicalSpace J]

/-- Finitely many orbits at any compact-open level. -/
@[expose] public def FiniteClasses (G : Geo J D H) : Prop :=
  ∀ K : Subgroup J, IsCO K → ∃ F : Finset D, ∀ d : D,
    ∃ x ∈ F, ∃ g, ∃ j ∈ K, ∃ v, G.view x (g,j,v) = d

variable [TopologicalSpace D] [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

set_option linter.unusedSectionVars false

namespace OK
include ok

public lemma isOpenPosMeasure : G.μ.IsOpenPosMeasure := by
  let := ok.compact; let := ok.t2; let := ok.borel; let := ok.countable
  let := ok.isHaarMeasure; let := ok.vol_isHaarMeasure; let := ok.noise_haar
  constructor
  rintro s hs ⟨d,hd⟩
  obtain ⟨U,hU,inj⟩ := ok.chart d
  obtain ⟨V,sub,ho,h1⟩ := mem_nhds_iff.mp (inter_mem hU
    ((hs.preimage (ok.continuous_view d)).mem_nhds (by simpa [ok.view_one])))
  have pos : 0 < G.frameMass V := by
    rw [frameMass_eq_prod]
    exact ho.measure_pos _ ⟨_,h1⟩
  rw [← ok.calibration d ho.measurableSet (inj.mono (sub.trans inter_subset_left))] at pos
  exact (pos.trans_le (measure_mono (image_subset_iff.mpr (sub.trans inter_subset_right)))).ne'

end OK

namespace Palette

/-- Unambiguous on the mask itself (not its closure). -/
def Good (K : Subgroup J) (a : G.Foot) :=
  InjOn (G.view a.base) ((a.mask : Set H) ×ˢ ((K : Set J) ×ˢ univ))

lemma glue {a b : G.Foot} (ha : Good K a) (hb : Good K b)
    (eq : a.base = b.base) (dj : Disjoint (a.tube K) (b.tube K)) :
    ∃ c : G.Foot, c.base = a.base ∧ Good K c ∧ c.tube K = a.tube K ∪ b.tube K := by
  obtain ⟨d,m⟩ := a
  obtain ⟨d',n⟩ := b
  change d = d' at eq
  subst d'
  let T := (K : Set J) ×ˢ (univ : Set G.V)
  refine ⟨⟨d,m ⊔ n⟩,rfl,?_,?_⟩
  · change InjOn (G.view d) (((m : Set H) ∪ (n : Set H)) ×ˢ T)
    rw [union_prod]
    rintro _ (hx|hx) _ (hy|hy) e
    · exact ha hx hy e
    · exact (disjoint_left.mp dj ⟨_,hx,rfl⟩ ⟨_,hy,e.symm⟩).elim
    · exact (disjoint_left.mp dj ⟨_,hy,rfl⟩ ⟨_,hx,e⟩).elim
    · exact hb hx hy e
  · exact (congrArg (G.view d '' ·) (union_prod ..)).trans (image_union ..)

variable (hK : IsCO K)
include ok hK

lemma piece (d : D) (g : H) {j : J} (hj : j ∈ K) (v) :
    ∃ a : G.Foot, a.base = d ∧ Good K a ∧ a.tube K ∈ 𝓝 (G.view d (g,j,v)) := by
  let := ok.isHaarMeasure
  obtain ⟨U,hU,h⟩ := ok.uniform_reads hK.isCompact
    (isCompact_singleton (x := G.view d (g,1,1)))
  have n : (g⁻¹ * ·) ⁻¹' U ∈ 𝓝 g :=
    (continuous_const.mul continuous_id').continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨m,ho,hg,hm⟩ := Jordan.exists_open G.ν n
  refine ⟨⟨d,m⟩,rfl,?_,(ok.tube_open hK.isOpen ho).mem_nhds ⟨_,⟨hg,hj,trivial⟩,rfl⟩⟩
  rintro ⟨x,k⟩ ⟨hx,hk⟩ ⟨y,l⟩ ⟨hy,hl⟩ e
  have eq : (g⁻¹*x,k) = (g⁻¹*y,l) := by
    apply h _ rfl
    · exact ⟨hm (subset_closure hx),hk⟩
    · exact ⟨hm (subset_closure hy),hl⟩
    · rw [ok.act,ok.act]
      simpa [show (1,1) = (1 : J × G.V) from rfl] using e
  simpa using eq

omit ok hK in
lemma empty (K : Subgroup J) (d : D) :
    ∃ a : G.Foot, a.base = d ∧ Good K a ∧ a.tube K = ∅ :=
  ⟨⟨d,⊥⟩,rfl,by rintro _ ⟨⟨⟩,_⟩,
    eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨_,⟨⟨⟩,_⟩,_⟩)⟩

lemma raw {N : ℕ} (d : Fin N → D)
    (hd : ∀ x, ∃ i g, ∃ j ∈ K, ∃ v, G.view (d i) (g,j,v) = x)
    {C : Set D} (hC : IsCompact C) :
    ∀ s, G.Stable K s → ∃ a : Fin N → G.Foot,
      (∀ i, (a i).base = d i ∧ Good K (a i) ∧ (a i).tube K ⊆ s) ∧
      Pairwise (fun i j => Disjoint ((a i).tube K) ((a j).tube K)) ∧
      s ∩ C ⊆ ⋃ i, (a i).tube K := by
  choose z ez gz hz using fun i => empty (G := G) K (d i)
  refine hC.induction_on ?_ ?_ ?_ ?_
  · intro s hs
    exact ⟨z, fun i => ⟨ez i,gz i, by simp [hz]⟩, fun i j _ => by simp [hz], by simp⟩
  · intro C C' sub ih s hs
    obtain ⟨a,ha,dj,cov⟩ := ih _ hs
    exact ⟨a,ha,dj,(inter_subset_inter Subset.rfl sub).trans cov⟩
  · intro C C' ih ih' s hs
    obtain ⟨a,ha,dj,cov⟩ := ih _ hs
    have st : G.Stable K (⋃ i, (a i).tube K) := by
      change G.Stable K (⨆ i, (a i).tube K)
      rw [← Finset.sup_univ_eq_iSup]
      exact Stable.sup _ (fun _ _ => ok.stable_tube hK _)
    obtain ⟨b,hb,dj',cov'⟩ := ih' _ (hs.sdiff st)
    have sep i j : Disjoint ((a i).tube K) ((b j).tube K) :=
      disjoint_left.mpr fun _ hx hy => ((hb j).2.2 hy).2 (mem_iUnion.mpr ⟨i,hx⟩)
    choose c ec gc eq using fun i => glue (ha i).2.1 (hb i).2.1
      ((ha i).1.trans (hb i).1.symm) (sep i i)
    refine ⟨c, fun i => ⟨(ec i).trans (ha i).1,gc i,(eq i).subset.trans (union_subset
      (ha i).2.2 ((hb i).2.2.trans sdiff_subset))⟩,?_,?_⟩
    · intro i j n
      rw [eq, eq]
      exact ((dj n).union_right (sep i j)).union_left ((sep j i).symm.union_right (dj' n))
    · simp_rw [eq, iUnion_union_distrib]
      rintro x ⟨hx,h|h⟩
      · exact .inl (cov ⟨hx,h⟩)
      · exact or_iff_not_imp_left.mpr fun n => cov' ⟨⟨hx,n⟩,h⟩
  · intro x _
    obtain ⟨i,g,j,hj,v,rfl⟩ := hd x
    obtain ⟨a,ea,ga,na⟩ := piece ok hK (d i) g hj v
    refine ⟨_,mem_nhdsWithin_of_mem_nhds na,?_⟩
    intro s hs
    obtain ⟨m,sub,_,eq⟩ := ok.cut_tube hK hs.1 hs.fixed a
    refine ⟨fun k => if k = i then ⟨a.base,m⟩ else z k,?_,?_,?_⟩
    · intro k
      dsimp only
      split
      · subst k
        exact ⟨ea,InjOn.mono (prod_mono sub Subset.rfl) ga,eq.subset.trans inter_subset_right⟩
      · exact ⟨ez k,gz k,by simp [hz]⟩
    · intro k l n
      by_cases h : k = i
      · simp [show l ≠ i from h ▸ n.symm,hz]
      · simp [h,hz]
    · refine subset_iUnion_of_subset i ?_
      simp [eq,inter_comm]

lemma shrink {a : G.Foot} (ha : Good K a) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : G.Foot, IsCompact (b.mask : Set H) ∧ b.Reads K ∧
      b.tube K ⊆ a.tube K ∧
      G.μ.real (a.tube K) ≤ G.μ.real (b.tube K) + ε := by
  let := ok.isHaarMeasure
  have pos := ok.vol_pos hK
  have eq := a.mask.isJordan.interior_mass_eq
  obtain ⟨C,sub,hC,le⟩ := Plaque.inner isOpen_interior.measurableSet
    (eq.trans_ne a.mask.finite) (div_pos hε pos)
  obtain ⟨m,_,cm,hm⟩ := Jordan.exists_between G.ν hC isOpen_interior sub
  let m' : Jordan G.ν := ⟨closure (m : Set H), ⟨⟨isClosed_closure.measurableSet,
    measure_mono_null frontier_closure_subset m.isJordan.null⟩,
    by simpa using m.isJordan.compact⟩⟩
  let b : G.Foot := ⟨a.base,m'⟩
  have sub' := hm.trans interior_subset
  have cmp : IsCompact (b.mask : Set H) := m.isJordan.compact
  have reads : b.Reads K := by
    unfold Foot.Reads
    rw [cmp.isClosed.closure_eq]
    exact InjOn.mono (prod_mono sub' Subset.rfl) ha
  refine ⟨b,cmp,reads,image_mono (prod_mono sub' Subset.rfl),?_⟩
  have v : G.ν.real C ≤ b.area := measureReal_mono (cm.trans subset_closure) m'.finite
  have bound : a.area ≤ b.area + ε / G.vol.real K :=
    (congrArg ENNReal.toReal eq.symm).le.trans (le.trans (by gcongr))
  rw [ok.tube_eq hK reads]
  refine (ok.tube_le hK a).trans ((mul_le_mul_of_nonneg_right bound pos.le).trans ?_)
  rw [add_mul,div_mul_cancel₀ _ pos.ne']

end Palette

include ok

/-- A bounded palette of footprints.
The number of footprints can be fixed before choosing the target plaque
and the loss tolerance. -/
public theorem OK.palette (fin : G.FiniteClasses) (hK : IsCO K) :
    ∃ N, ∀ {s}, G.Stable K s → ∀ {ε : ℝ}, 0 < ε → ∃ a : Fin N → G.Foot,
      (∀ i, IsCompact ((a i).mask : Set H) ∧ (a i).Reads K ∧
        (a i).tube K ⊆ s) ∧
      Pairwise (fun i j => Disjoint ((a i).tube K) ((a j).tube K)) ∧
      G.μ.real (s \ ⋃ i, (a i).tube K) < ε := by
  let := ok.prob
  obtain ⟨F,hF⟩ := fin K hK
  let N := Fintype.card F
  let e : F ≃ Fin N := Fintype.equivFin _
  let d (i) := (e.symm i).val
  have hd : ∀ x, ∃ i g, ∃ j ∈ K, ∃ v, G.view (d i) (g,j,v) = x := by
    intro x
    obtain ⟨y,hy,g,j,hj,v,rfl⟩ := hF x
    exact ⟨e ⟨y,hy⟩,g,j,hj,v,by simp [d]⟩
  refine ⟨N,?_⟩
  intro s hs ε hε
  let δ := ε / (N+2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,cs,hC,le⟩ := Plaque.inner hs.measurableSet (measure_ne_top G.μ _) hδ
  obtain ⟨a,ha,dj,cov⟩ := Palette.raw ok hK d hd hC s hs
  choose b cmp reads sub bound using fun i => Palette.shrink ok hK (ha i).2.1 hδ
  have dj' : Pairwise (fun i j => Disjoint ((b i).tube K) ((b j).tube K)) :=
    fun i j n => (dj n).mono (sub i) (sub j)
  have bs i := (sub i).trans (ha i).2.2
  refine ⟨b, fun i => ⟨cmp i,reads i,bs i⟩,dj',?_⟩
  have m (x : G.Foot) := (ok.small_tube hK x).measurableSet
  rw [measureReal_sdiff (iUnion_subset bs) (.iUnion fun _ => m _),
    measureReal_iUnion_fintype dj' (fun _ => m _)]
  have cc : G.μ.real C ≤ ∑ i, (G.μ.real ((b i).tube K) + δ) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => bound i)
    rw [← measureReal_iUnion_fintype dj (fun _ => m _)]
    exact measureReal_mono ((subset_inter cs Subset.rfl).trans cov)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at cc
  linarith [show δ * (N+2) = ε from div_mul_cancel₀ _ (by positivity)]

end OAI.NumberTheory.Langlands.Plaque.Geo
