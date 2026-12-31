module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.HingeBrackish
public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase
public import OAI.NumberTheory.Langlands.AG.ChowBuild
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canopy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.Degree
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WhirProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CanvasProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SheetProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.SteamProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Producing the weights on a mild pixel; conclusion
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish

open AG Space _root_.CategoryTheory

/-!
## Extending a brine arbitrarily to a linear form
-/

section

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Extend integration on finite-weight clopens to an arbitrary linear functional.
No global positivity, invariance or continuity is claimed; only a convenience for
manipulating locally constant functions supported on such clopens. -/
theorem charge_extension (w : Set X → ℝ≥0∞) (h : w ∅ = 0)
    (hadd : ∀ {s t}, IsClopen s → IsClopen t → Disjoint s t → w (s ∪ t) = w s + w t) :
    ∃ L : (X → ℝ) →ₗ[ℝ] ℝ, ∀ {s}, IsClopen s → w s ≠ ⊤ →
      L (s.indicator 1) = (w s).toReal := by
  -- First extend w to a measure (countable subadditivity from compactness).
  let C := {s : Set X | IsClopen s}
  have hC : IsSetRing C :=
    ⟨isClopen_empty, fun _ _ => IsClopen.union,
      fun _ _ hs ht => IsClopen.inter hs (IsClopen.compl ht)⟩
  let := MeasurableSpace.generateFrom C
  let m := hC.addContent_of_union w h @hadd
  have hsub : m.IsSigmaSubadditive := by
    intro f hf hu
    change IsClopen _ at hu
    obtain ⟨t, ht⟩ := hu.isClosed.isCompact.elim_finite_subcover f
      (fun i => IsClopen.isOpen (hf i)) subset_rfl
    rw [ht.antisymm (iUnion₂_subset fun i _ => subset_iUnion f i)]
    exact (addContent_biUnion_le hC (fun i _ => hf i)).trans (ENNReal.sum_le_tsum _)
  let μ := m.measure hC.isSetSemiring le_rfl hsub
  have hμ {s} (hs : s ∈ C) : μ s = w s :=
    m.measure_eq hC.isSetSemiring rfl hsub hs
  -- Extend integration from the subspace of integrable functions.
  let S : Submodule ℝ (X → ℝ) := {
    carrier := {f | Integrable f μ}
    zero_mem' := integrable_zero _ _ _
    add_mem' := Integrable.add
    smul_mem' := fun c _ hf => Integrable.smul c hf }
  let I : S →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f.1 x ∂μ
    map_add' := fun f g => integral_add f.2 g.2
    map_smul' := fun c f => integral_smul c f.1 }
  obtain ⟨L, hL⟩ := I.exists_extend
  refine ⟨L, fun {s} hs hw => ?_⟩
  have hm : MeasurableSet s := MeasurableSpace.measurableSet_generateFrom hs
  have hf : s.indicator 1 ∈ S :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (by rwa [hμ hs]))
  rw [← hμ hs]
  exact (LinearMap.congr_fun hL ⟨_, hf⟩).trans (integral_indicator_one hm)

lemma extends_exists {R : Roster} {D : Setting R} (ω : Brine D) : ∃ ν, Extends ω ν := by
  obtain ⟨L, hL⟩ := charge_extension ω.val ω.empty ω.union
  let toFn : LocallyConstant D.Stone ℝ →ₗ[ℝ] (D.Stone → ℝ) := {
    toFun := fun f => ⇑f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨L.comp toFn, fun s hs hw => ?_⟩
  rw [Setting.Trace.amount_eq _ hs]
  change L ⇑(LocallyConstant.charFn ℝ hs) = _
  rw [LocallyConstant.coe_charFn]
  exact hL hs hw

end

/-!
## The local weight formula

Like `Reading.Gauge`, use the umbrella and collapse the section list to finite.
We can still take nonnegative weights on cells of label space: assign zero on
infinite-charge cells. To check the formula with support restriction as
in `HingeTransfer`, we need only the weights on finite-charge cells. No attempt
to extend the invariant brine to an invariant trace.
-/

section

open Set

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {P : O.spAct.gd.Pixel} {ν : D.Trace}

lemma mono {s t : Set D.Stone} (ω : Brine D) (hs : IsClopen s) (ht : IsClopen t)
    (h : s ⊆ t) : ω.val s ≤ ω.val t := by
  rw [← union_sdiff_cancel h, ω.union (t := t \ s) hs (ht.inter hs.compl) disjoint_sdiff_right]
  exact le_self_add

lemma by_cell {ι : Type} [Fintype ι] (ν : D.Trace) {p : D.Stone → ι}
    (hp : IsLocallyConstant p) (f : LocallyConstant D.Stone ℝ)
    (v : ι → ℝ) (h : ∀ d, f d = v (p d)) :
    ν f = ∑ i, ν.amount {d | p d = i} * v i := by
  classical
  have e : f = ∑ i, v i • LocallyConstant.charFn ℝ (hp.isClopen_fiber i) := by
    ext d
    change _ = LocallyConstant.evalₗ ℝ d _
    rw [map_sum]
    simp [h, LocallyConstant.coe_charFn, Set.indicator]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, ν.amount_eq (hp.isClopen_fiber i), mul_comm]

variable {ω : Brine D}

lemma local_table {ι : Type} [Fintype ι]
    (hν : Extends ω ν) (hm : Mild ω r P.set)
    {p : D.Stone → ι} (hp : IsLocallyConstant p)
    (b : Badge S R.home) (y : ι → O.sp R.home) (j : R.JAllᵐᵒᵖ)
    (e : ∀ d, r.lands b d = y (p (j • d)))
    (v : O.sp R.home → ℝ) (hv : ∀ a, ratPt a ∉ P.set → v a = 0) :
    ν (r.table b.inspector v) = ∑ i, (ω.val {d | p d = i}).toReal * v (y i) := by
  have lc : IsLocallyConstant (r.lands b) :=
    IsLocallyConstant.iff_isOpen_fiber.mpr (r.lc b.inspector)
  have hp' : IsLocallyConstant (fun d => p (j • d)) :=
    hp.comp_continuous (continuous_const_smul j)
  rw [by_cell ν hp' _ (fun i => v (y i)) (fun d => congrArg v (e d))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ratPt (y i) ∈ P.set
  · have hi := hp'.isClopen_fiber i
    have fin := ne_top_of_le_ne_top (hm b (y i) h)
      (mono ω hi (lc.isClopen_fiber _)
        (fun d hd => (e d).trans (congrArg y hd)))
    have mass : ω.val {d | p (j • d) = i} = ω.val {d | p d = i} :=
      ω.invariant j.unop (hp.isClopen_fiber i)
    rw [hν _ hi fin, mass]
  · rw [hv _ h, mul_zero, mul_zero]

lemma weights [ChartedAPI R.k] [MiniEtaleAPI R.k] [Gutters R] [WetAPI R]
    (ho : O.Valid) (ha : PerfectQP (S.atlas O.level))
    (hν : Extends ω ν) (hm : Mild ω r P.set) :
    Nonempty (Weights r P ν) := by
  obtain ⟨t, surj⟩ := r.scan.umbrella ha (WetAPI.sp ho)
  obtain ⟨n, p, s, hp, hs⟩ := rainLCCode t.lc
  let w (i : Fin n) := (ω.val {d | p d = i}).toReal
  obtain ⟨ch⟩ := channels w
  refine ⟨⟨t.U, t.q, t.chart, surj, Fin n, fun i => t.σ (s i), fun _ => t.over _,
    w, fun _ => ENNReal.toReal_nonneg, ch, ?_⟩⟩
  intro b x hx v hv
  let k : Rain.Prism R.k := ⟨R.k⟩
  obtain ⟨g, -, hg⟩ := t.spec k x b.inspector hx.symm
  refine local_table hν hm hp b (fun i => (t.σ (s i)).app x) g⁻¹ ?_ v hv
  intro d
  rw [hs]
  simpa only [smul_inv_smul] using! (hg (g⁻¹ • d)).symm

end

/-!
## Scoped degrees: relative conclusion (like `Shape.RateJoint`)
-/

section

open Shape

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [MiniEtaleAPI R.k] [ECyAPI R.k] [Cup.API R.k]
  [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]
  [ChowPointAPI R.k] [LocalDegreeAPI R.k] [EmbeddingAPI]
  [EtaleModelAPI R.k] [QPFlatAPI R.k] [ChartPullFlat R.k] [ChowModelAPI R.k]
  [RiseAPI R] [Gutters R] [WetAPI R] [Ground.Basis R.toGround]
  [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]

public theorem brineJoint (S : Shape R) [S.CanopyAPI] [S.BedAPI] [S.OrbitLaw] [S.WeightLaw] :
    BrineAPI S := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  have : S.Canvas := canvas
  have : Reading.Steam R.k := Reading.steam
  have : Reading.WeightAtlas.Sheer R.k := Reading.sheer
  have : S.EnvelopeAPI := sheetProof Canvas.pqp fun l _ => (S.bed l).fresh.toAiry
  constructor
  intro D ω
  obtain ⟨ν, hν⟩ := extends_exists ω
  refine ⟨ν, hν, ?_⟩
  intro O _ ho r P hm
  obtain ⟨M⟩ := weights ho (Canvas.pqp _) hν hm
  exact M.scoped_degree ho

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish
