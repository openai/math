module

public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorFlag
public import OAI.Yamabe.TorusCap.FlagSide
public import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Yamabe.Degree.UpperCompactness
import OAI.Yamabe.TorusCap.Chambers.Chamber
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.TorusCap.ChamberDegree.RowIdentities

namespace OAI

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole Yamabe.TorusCap.Chambers

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData

variable (e : ExteriorData)

/-! ### Gauge groups: flags versus weak test -/

@[expose] section

/-- Boundary gauge for weak tests. -/
abbrev cenGauge (t : TorusAngles) : e.i.Group (parallelSubgroup t) →G CentralizerGroup t.roots :=
  e.i.gw (parallelSubgroup t)

/-- Boundary gauge for flag tests. -/
abbrev diagGauge : e.i.Group torusSubgroup →G CentralizerGroup ∅ :=
  e.i.gw torusSubgroup

/-- Inclusion of flag gauges in the weak test group. -/
def inc (t : TorusAngles) : e.i.Group torusSubgroup →G e.i.Group (parallelSubgroup t) :=
  LiePullback.lift (e.i.gi torusSubgroup) ((CentralizerGroup.incl (Finset.empty_subset _)).comp e.diagGauge)
    fun g => g.cond.trans (parallelInclusion_incl t (e.diagGauge g)).symm

end

lemma gi_inc (t : TorusAngles) (g : e.i.Group torusSubgroup) :
    e.i.gi (parallelSubgroup t) (e.inc t g) = e.i.gi torusSubgroup g := rfl

lemma cenGauge_inc (t : TorusAngles) (g : e.i.Group torusSubgroup) :
    e.cenGauge t (e.inc t g) = CentralizerGroup.incl (Finset.empty_subset _) (e.diagGauge g) := rfl

lemma actF_eq_pull (t : TorusAngles) :
    e.i.constrainedAction torusSubgroup = (e.i.constrainedAction (parallelSubgroup t)).pull (e.inc t) := rfl

/-- Passing to diagonal boundary gauge is restriction along a fiber product.
The centralizer projection is submersive on Lie algebras since
the interior boundary restriction already has that property. -/
theorem DegreeHypotheses.flagSide {e : ExteriorData} (he : e.DegreeHypotheses) (t : TorusAngles) :
    FlagSide (e.cenGauge t) (e.inc t) e.diagGauge where
  embedding := by
    let ι := CentralizerGroup.incl (Finset.empty_subset t.roots)
    have hi : Isometry ι := fun _ _ => rfl
    exact IsEmbedding.of_comp (e.inc t).continuous
      (LiePullback.isEmbedding_pair e.i.gaugeTrace (parallelSubgroup t).traceHom).continuous
      (((IsEmbedding.id (X := e.i.GaugeGroup)).prodMap hi.isEmbedding).comp
        (LiePullback.isEmbedding_pair e.i.gaugeTrace torusSubgroup.traceHom))
  range_inc g := by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨e.diagGauge h, (e.cenGauge_inc t h).symm⟩
    · rintro ⟨k, hk⟩
      have h : e.i.gaugeTrace g.fst = torusInclusion k :=
        g.cond.trans ((congrArg (parallelInclusion t) hk).symm.trans (parallelInclusion_incl t k))
      exact ⟨LiePullback.mk g.fst k h, LiePullback.ext rfl hk⟩
  comm g := (e.cenGauge_inc t g).symm
  surjective := LiePullback.surjective_dLie_sndG e.i.gaugeTrace (parallelSubgroup t).traceHom he.good.surjective

/-! ### Guard and ellipticity -/

namespace DegreeHypotheses

variable {e} (he : e.DegreeHypotheses) {t : TorusAngles}
include he

lemma isOpen_U (ht : t ∈ alcove) : IsOpen (e.U t) :=
  he.openU.preimage ((continuous_const (y := (⟨t, ht⟩ : alcove))).prodMk continuous_id)

lemma stableT (ht : t ∈ alcove) : (e.i.constrainedAction torusSubgroup).Stable (e.U t) :=
  fun g => he.stable ht (e.inc t g)

lemma freeT {x : e.i.Configurations} (hx : e.Admitted t x) : (e.i.constrainedAction torusSubgroup).Free x :=
  fun {g} h => (he.flagSide t).embedding.injective
    ((he.free hx (g := e.inc t g) h).trans (map_one _).symm)

theorem fredholm_weak (t : TorusAngles) : e.i.Fredholm (weakBoundaryTarget t) (weakRow t) :=
  he.elliptic t _ _ (valid_weak t) (adm_weak t)

theorem fredholm_flag (c : Chamber) (t : TorusAngles) : e.i.Fredholm (flagBoundaryTarget c t)
    (flagRow c t) :=
  he.elliptic t _ _ (valid_flag c t) (adm_flag c t)

end DegreeHypotheses

/-! ### Weak test -/

lemma admitted_iff_nonres {t : TorusAngles} (ht : t ∈ alcove) (hn : t.res = ∅)
    (x : e.i.Configurations) :
    e.Admitted t x ↔ x ∈ e.weakSol t := by
  simp only [Admitted, ht, true_and, supported_iff_weakRow hn]
  exact and_congr Iff.rfl (Prod.ext_iff (x := e.i.equationWithTrace (weakRow t) x) (y := 0)).symm

namespace DegreeHypotheses

variable {e} (he : e.DegreeHypotheses)
include he

theorem admitted_compact (t : TorusAngles) :
    IsCompact ((e.i.constrainedAction (parallelSubgroup t)).orbitProjection '' {x | e.Admitted t x}) := by
  obtain ⟨_, h⟩ := he.fredholm_weak t
  have := h.aGood.metrizableSpace
  apply IsSeqCompact.isCompact
  intro z hz
  choose x hx hxz using hz
  obtain ⟨t', y, hy, s, hs, ht, g, hg⟩ := he.compact (fun _ => t) x hx
  have : t' = t := tendsto_nhds_unique ht tendsto_const_nhds
  subst t'
  refine ⟨_, ⟨y, hy, rfl⟩, s, hs, ?_⟩
  exact (((e.i.constrainedAction (parallelSubgroup t)).continuous_q.tendsto _).comp hg).congr
    fun n => ((e.i.constrainedAction (parallelSubgroup t)).q_act (e.inc t (g n)) _).trans (hxz _)

/-- All guarded zeros of the weak test form an island when t is matter-nonresonant.
At matter resonance one would need further conditions. -/
theorem isolatedLocus_weakSol {t : TorusAngles} (ht : t ∈ alcove) (hn : t.res = ∅) :
    Degree.IsolatedLocus (e.i.constrainedAction (parallelSubgroup t)) (e.i.equationWithTrace (weakRow t)) (e.weakSol t) where
  stable := by
    intro g _ hx
    refine ⟨he.stable ht g hx.1, ?_⟩
    obtain ⟨_, h⟩ := he.fredholm_weak t
    rw [h.equiv, hx.2, map_zero]
  zero _ hx := hx.2
  free _ hx := he.free ((e.admitted_iff_nonres ht hn _).mpr hx)
  compact := by
    rw [← show {x | e.Admitted t x} = e.weakSol t from
      Set.ext (e.admitted_iff_nonres ht hn)]
    exact he.admitted_compact t
  isolated _ hx := ((he.isOpen_U ht).eventually_mem hx.1).mono fun _ hy hy' => ⟨hy, hy'⟩

end DegreeHypotheses

/-! ### Flag test -/

lemma admitted_flag (c : Chamber) {t : TorusAngles} (ht : t ∈ c.cell) {x : e.i.Configurations}
    (hx : x ∈ e.flagSol c t) : e.Admitted t x :=
  ⟨ht.1, hx.1, congrArg Prod.fst hx.2,
    supported_of_flagRow c ht (congrArg Prod.snd hx.2)⟩

namespace DegreeHypotheses

variable {e} (he : e.DegreeHypotheses)
include he

lemma stable_flag (c : Chamber) {t : TorusAngles} (ht : t ∈ c.cell) :
    (e.i.constrainedAction torusSubgroup).Stable (e.flagSol c t) := by
  intro g _ hx
  refine ⟨he.stableT ht.1 g hx.1, ?_⟩
  obtain ⟨_, h⟩ := he.fredholm_flag c t
  rw [h.equiv, hx.2, map_zero]

omit he in
private lemma flag_closed (c : Chamber) :
    IsClosed {p : c.cell × TangentialTrace | flagRow c p.1 p.2 = 0} := by
  simp only [flagRow_eq_zero_iff]
  refine isClosed_eq ?_ continuous_const
  exact (((continuousOn_reject c).domRestrict).comp continuous_fst).clm_apply
    (continuous_snd.sub (referenceTrace.continuous.comp (continuous_subtype_val.comp continuous_fst)))

/-- The guarded flag-test zeros (modulo gauges) satisfy UpperCompact over
a *closed* chamber. Each such solution belongs to the admitted envelope.
Joint limits in that envelope are guarded solutions by continuous variation
of the rejected-mode projection up to chamber boundaries. -/
theorem flag_upper (c : Chamber) (t : c.cell) :
    Degree.UpperCompact (fun u : c.cell => (e.i.constrainedAction torusSubgroup).orbitProjection '' e.flagSol c u) t := by
  obtain ⟨_, h⟩ := he.fredholm_flag c t
  have := h.aGood.metrizableSpace
  apply Degree.UpperCompact.of_compact_graph
  apply IsSeqCompact.isCompact
  intro z hz
  choose x hx hxz using hz
  obtain ⟨v, y, hy, s, hs, hv, g, hg⟩ := he.compact (fun n => (z n).1) x
    (fun n => e.admitted_flag c (z n).1.2 (hx n))
  let u : c.cell := ⟨v, c.isCompact_cell.isClosed.mem_of_tendsto hv
    (Eventually.of_forall fun n => (z (s n)).1.property)⟩
  have hu : Tendsto (fun n => (z (s n)).1) atTop (𝓝 u) := tendsto_subtype_rng.mpr hv
  refine ⟨(u, (e.i.constrainedAction torusSubgroup).orbitProjection y), ⟨y, ?_, rfl⟩, s, hs,
    hu.prodMk_nhds (my := fun n => (z (s n)).2) ?_⟩
  · refine ⟨hy.2.1, Prod.ext hy.2.2.1 ?_⟩
    refine (flag_closed c).mem_of_tendsto
      (hu.prodMk_nhds ((he.good.contDiff_tr.continuous.tendsto _).comp hg)) ?_
    exact Eventually.of_forall fun n => congrArg Prod.snd
      (he.stable_flag c (z (s n)).1.property (g n) (hx _)).2
  · exact (((e.i.constrainedAction torusSubgroup).continuous_q.tendsto _).comp hg).congr
      fun n => ((e.i.constrainedAction torusSubgroup).q_act (g n) _).trans (hxz _)

theorem isolatedLocus_with_constraint (c : Chamber) {t : TorusAngles} (ht : t ∈ c.cell) :
    Degree.IsolatedLocus (e.i.constrainedAction torusSubgroup) (e.i.equationWithTrace (flagRow c t)) (e.flagSol c t) where
  stable := he.stable_flag c ht
  zero _ hx := hx.2
  free _ hx := he.freeT (e.admitted_flag c ht hx)
  compact := (he.flag_upper c ⟨t, ht⟩).1
  isolated _ hx := ((he.isOpen_U ht.1).eventually_mem hx.1).mono fun _ hy hy' => ⟨hy, hy'⟩

end DegreeHypotheses
end Yamabe.TorusCap.ChamberDegree.ExteriorData

end

end

end OAI
