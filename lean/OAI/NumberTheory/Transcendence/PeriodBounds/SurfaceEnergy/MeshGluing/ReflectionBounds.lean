module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SamplingDistances
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.SamplingLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.TentBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ReflectionCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Distances
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.FaceMatching
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.HolderEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AssignmentOnMesh
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DegreeAddition
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLift

/-!
# Reflection and gluing: concluding assembly

MeshGluing assembly steps for the geometry and face change inputs;
`Silver` from `Principle`; totals over components (`ReflectionSplitting`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
open WeakCalculus
universe u

/-! ## Geometry and face changes -/

theorem Geometry.of_prerequisites [DigitBand.{0}] : Geometry where
  room n _ hK := by
    obtain ⟨A,hA,h⟩ := DigitBand.round.{0} n hK le_rfl
    refine ⟨A,hA,h.mono ?_⟩
    intro r hr _ _ _ _ _ _ _ _ _ hp hb hg hd
    exact hr hp hb hg (Gauge.right hd)

theorem Ground.of_prerequisites [DigitBand.{0}] [Twist] : Ground where
  tape hp hd := (DigitBand.harness.{0} hp (Gauge.right hd)).tape
  bound hg := Twist.bounded hg

theorem Stitching.of_prerequisites [EdgeCharts] : Stitching where
  off hp hq neg := by
    obtain ⟨e,src,_,move,_,hol⟩ := (hp.closed.change hq.closed neg).hol hp hq
    rw [src] at move hol
    exact ⟨e,⟨hp.toPresents.notMem_seam _,fun i => move i _⟩,hol⟩

theorem FixedHoles.of_prerequisites [EdgeCharts] : FixedHoles where
  transfer hp hq neg frame hs := by
    obtain ⟨e,src,_,move,he⟩ := hp.face_hol hq neg frame
    exact hs.map e he (src.symm ▸ mapsTo_image _ _) (fun _ => move _)
  legal hp hw h := ⟨(legal_puff hp h).puff_base hw,legal_puff hp h⟩

theorem MeshEnergyBounds.of_prerequisites [EdgeCharts] : MeshEnergyBounds where
  stitching := Stitching.of_prerequisites
  treaty := FixedHoles.of_prerequisites
  weaver := inferInstance

/-! ## Reflection -/

section

variable {ι : Type} [Finite ι]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  {M N : Mesh ι} {f : ι → ℂ → X} {L : ℝ≥0} {g h : Cloth ι}

private lemma displayed [MeshCosts.ConformalMeshes]
    (m : M.Closed) (fit : M.Fits f) (hg : g.Smooth) :
    Displays M g f (price M g f) := by
  obtain ⟨_,_,_,_,_,hp,F,hF⟩ := MeshCosts.ConformalMeshes.house m hg fit
  apply Classical.epsilon_spec
  exact ⟨_,_,_,_,inferInstance,_,F,hp,hF,rfl⟩

variable [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [Principle.{u}]

private lemma image_of {a b}
    (lip : FaceLip L f) (ha : Displays M g f a) (hb : Displays N h f b) :
    Mirror a b (charge g f) (charge h f) (N.neg = M.rev.neg) (N.neg = M.neg) := by
  obtain ⟨_,_,_,_,_,_,hp,hF,rfl⟩ := ha
  obtain ⟨_,_,_,_,_,_,hq,hG,rfl⟩ := hb
  exact Principle.law hp hq lip hF hG

end

theorem Silver.of_prerequisites [Principle.{u}] [MeshCosts.ConformalMeshes] [MeshCosts.Satin.{u}] [MeshCosts.CuspComparison.{u}] :
    Silver.{u} := by
  intro _ _ _ _ _ _ _ _ _ _ M f L m fit lip g hg
  have p := displayed m fit hg
  have rev (h) (hh : Cloth.Smooth h) :=
    image_of lip p (displayed m.rev fit.rev hh)
  refine {
    reverse := ⟨m.rev,fit.rev⟩
    realizes := p
    agrees := ?_
    finite := (rev g hg).finite
    reflection := fun h hh => (rev h hh).reflection rfl
    odd := fun h hh => (rev h hh).odd rfl
    invariant := fun _ hh => (image_of lip p (displayed m fit hh)).invariant rfl
    repair := fun _ n ori hf => ((image_of lip p (displayed n hf hg)).repair ori rfl).symm
    extension := ?_
    price_congr := fun _ hh => (image_of lip (displayed m fit hh) p).repair rfl
  }
  · intro _ _ _ _ _ F hp hF
    have a : Displays M g f (cost F) := ⟨_,_,_,inferInstance,_,F,hp,hF,rfl⟩
    exact ⟨hp.toPresents.compact,
      MeshCosts.Satin.hold hp F (lip.congr fun i => (hF i).symm),
      (image_of lip a p).repair rfl rfl⟩
  · intro k e
    have d : Displays M g f (price M g k) := by
      obtain ⟨_,_,_,_,_,F,hp,hF,eq⟩ := displayed m (fit.congr fun i => (e i).symm) hg
      exact ⟨_,_,_,inferInstance,_,F,hp,fun i => (hF i).trans (e i),eq⟩
    exact ⟨MeshCosts.charge_congr e _,(image_of lip d p).repair rfl rfl⟩

/-! ## Components -/

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

private lemma wingHol (j : ConnectedComponents S) :
    Hol (fun x : Wing S j => x.1) := contMDiff_subtype_val

private lemma wingNice (j : ConnectedComponents S) :
    IsClosed (Wing S j : Set S) ∧ ConnectedSpace (Wing S j) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
  change IsClosed (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) ∧
    ConnectedSpace (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact ⟨isClosed_connectedComponent,
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent⟩

private lemma wingFinite [CompactSpace S] : Finite (ConnectedComponents S) := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  exact finite_of_compact_of_discrete

local instance wingCompact [CompactSpace S] (j : ConnectedComponents S) :
    CompactSpace (Wing S j) := isCompact_iff_compactSpace.mp (wingNice j).1.isCompact

variable [IsSurface S] [CompactSpace S]

private lemma wingCover (j : ConnectedComponents S) (s : Set S) :
    IsCoveringMapOn (fun x : Wing S j => x.1) s :=
  ((isLocalHomeomorph_iff_isCoveringMap (E := Wing S j)).mp
    (Wing S j).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isCoveringMapOn.mono
      (subset_univ _)

variable [Signal] {ι : Type} {P : ι → Port S}

private lemma partExists (h : Legal P) : ∃ Q, PartReads P Q := by
  unfold PartReads
  suffices g : ∀ j, ∃ q : Cast P j → Port (Wing S j), Legal q ∧
      ∀ i, (q i).level = (P i.val).level ∧
      EqOn (Subtype.val ∘ (q i).tile) (P i.val).tile (closedBall 0 (P i.val).radius) from
    Classical.skolem.mp g
  intro j
  obtain ⟨Q,b,_,_⟩ := Signal.lift (wingHol j) h (fun _ => wingCover _ _)
  let k (i : Cast P j) : Landing (fun x : Wing S j => x.1) P :=
    ⟨i.val,⟨⟨_,i.property⟩,rfl⟩⟩
  refine ⟨Q ∘ k,b.legal.comp (fun _ _ e => Subtype.ext (congrArg Sigma.fst e)),
    fun i => ⟨b.level (k i),fun z hz => b.disk _ _ ?_⟩⟩
  rwa [Port.radius, b.level]

private lemma partReads (h : Legal P) {Q} (hq : PartReads P Q) (j) :
    Reads (Q j) P Subtype.val Subtype.val := by
  refine Signal.reads (wingHol j) (Signal.upgrade (wingHol j) h
    (fun _ => wingCover _ _) ⟨(hq j).1,fun i => ((hq j).2 i).1,?_,?_⟩)
  · intro i z hz
    obtain ⟨l,e⟩ := (hq j).2 i
    rw [Port.radius,l] at hz
    exact e hz
  · intro i t ht
    have hi : ConnectedComponents.mk (P i).center = j := by rw [← ht]; exact t.2
    let k : Cast P j := ⟨i,hi⟩
    exact ⟨k,rfl,Subtype.ext ((((hq j).2 k).2 (mem_closedBall_self (P i).radius_pos.le)).trans
      ht.symm)⟩

private lemma result [Charge.{u}] [FieldRecovery.Course.{u}]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X] :
    Breaks S X where
  finite := wingFinite
  fields j := ⟨inferInstance,inferInstance,(wingNice j).2,wingHol j⟩
  costs f hf := by
    let : Finite (ConnectedComponents S) := wingFinite
    exact ⟨fun j => hf.comp_hol (wingHol j), FieldRecovery.bunch wingHol
      (Equiv.sigmaFiberEquiv ConnectedComponents.mk).bijective hf⟩
  fees P h := by
    let : Finite (ConnectedComponents S) := wingFinite
    refine ⟨partExists h,fun i => (h.sound i).component,fun j => inferInstance,?_⟩
    intro Q hq a
    have r := (Charge.for_fee h X).pull_sum (d := 1) (fun j => (hq j).1) (partReads h hq)
    have n (i) : {x : Sigma (Cast P) | x.2.val = i}.ncard = 1 := by
      let e := Equiv.sigmaFiberEquiv (fun i => ConnectedComponents.mk (P i).center)
      change (e ⁻¹' {i}).ncard = 1
      rw [← Equiv.image_symm_eq_preimage, image_singleton, ncard_singleton]
    simpa only [Function.comp_def,Nat.cast_one,one_mul] using (r n a).symm
  empty P a := by
    have h : Legal P := ⟨isEmptyElim,fun {i} => isEmptyElim i⟩
    have e : a = fun _ => Classical.ofNonempty := Subsingleton.elim _ _
    rw [e]
    exact (Charge.for_fee h X).const _

end

theorem ReflectionSplitting.of_prerequisites [Charge.{u}] [FieldRecovery.Course.{u}] [Signal] : ReflectionSplitting.{u} := by
  intro _ _ _ _ _ X _ _ _ _ _ _ _
  exact result X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
