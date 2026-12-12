module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.DiskSubmean
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteSubmean
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.IntegralBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckGroups
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.HolderEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothTriangles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.CoverRealization
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.EnergyComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.MeshTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.LipschitzCriterion
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.DiskScaling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.MarkedConvexity

/-!
# Field costs over compact surfaces

*Arithmetic estimates* §C finite-monodromy bridges:

* `Buoy` via general energy bounds;
* `CoverSelection`, `Turret` and `LiftConstruction` via finite covers and lifting;
* `Bounty` via `Cargo`: primitive bills agree with covering convention
  (smooth and mesh cases);
* `SmoothSubmean` (convex and submean statements).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open MeshCosts Triangulation
open scoped unitInterval

universe u

theorem Buoy.of_prerequisites [Satin.{u}] [CuspComparison.{u}] : Buoy.{u} where
  hold hp _ _ _ _ hl := Satin.hold hp _ hl
  chordHold hf hg := hf.chord_fixed hg
  -- Directly for energy; argument adapted from MeshCosts.Dab's estimates for a Form.
  bound := by
    intro ι _ g hg L
    have good (i) : Good (g i) := ⟨hg.contDiff i,hg.pos i⟩
    choose c hc using fun i => CuspComparison.bound.{u} (good i) L
    refine ⟨∑' i, ∫ _ in patch, c i, ?_⟩
    intro _ _ _ _ _ _ lip
    exact Summable.tsum_le_tsum (fun i =>
      integral_mono_ae (CuspComparison.dir (good i) ⟨_,lip i⟩)
        (integrableOn_const (hs := isCompact_patch.measure_lt_top.ne)) (hc i (lip i)))
      (summable_of_hasFiniteSupport (toFinite _)) (summable_of_hasFiniteSupport (toFinite _))

/-! ## Lifting -/

section

variable {S U T ι : Type} [TopologicalSpace S] [TopologicalSpace U]
  [TopologicalSpace T] {q : U → S} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
  {M : Mesh ι} {N : Subgroup (deck q)} {d : ℕ} {b : T → S} {r : U → T}

private lemma piece (h : Yard N d b r) (hp : M.Presents p)
    (hq : Reg q) (hl : Lifts p q ℓ) :
    ∃ M' t, LocalCoverData M p ℓ N d b r M' t := by
  obtain ⟨t,ht⟩ := hp.exists_sheets h.b_reg.cover h.pos h.card
  obtain ⟨M',hm,link⟩ := ht.presents_link hp h.b_reg.cover
  obtain ⟨v,hv⟩ := hm.exists_lifts h.r_reg.cover h.r_reg.surj
  refine ⟨M',t,h,ht,link,hm,fun a => ?_⟩
  have l : Lifts p q (fun i => v (i,a.2)) :=
    ⟨fun _ => hv.continuous _,fun i _ hz =>
      ((h.comm _).symm.trans (congrArg b (hv.eq _ hz))).trans (ht.eq_apply _ hz)⟩
  obtain ⟨γ,e⟩ := hl.change l hq a.1
  exact ⟨γ,fun _ hz => (congrArg r (e hz)).trans (hv.eq _ hz)⟩

end

theorem CoverSelection.of_prerequisites [Boarding] : CoverSelection where
  choose hp hq hl N _ := by
    obtain ⟨_,_,b,r,d,t2,hb,hr,pos,card,comm,fiber⟩ := Boarding.small hq N
    refine ⟨d,_,_,t2,b,r,?_⟩
    exact piece ⟨hb,hr,pos,card,comm,fiber⟩ hp hq hl

theorem Turret.of_prerequisites [CoverSelection] [WeakCalculus.EdgeCharts] : Turret where
  choose := by
    intro _ _ _ _ _ _ g _ _ _ _ _ hp hc hg hq hl N _
    obtain ⟨d,T,_,_,_,r,M',t,h⟩ := CoverSelection.choose hp hq hl N
    have g' : Cloth.Smooth (g ∘ (Prod.fst : _ × Fin d → _)) :=
      ⟨fun _ => hg.contDiff _,fun _ => hg.pos _⟩
    obtain ⟨_,hs,ht⟩ := WeakCalculus.EdgeCharts.realize h.presents (h.link.closed hc) g'
    exact ⟨d,T,_,_,hs,h.presents.compact,r,M',t,h.tall ht⟩

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
  {q : U → S}

private lemma yard [Hull] [Hoist] (hq : Reg q) (r : Roof q)
    {N : Subgroup (deck q)} (hn : r.ψ.ker ≤ N) :
    Yard N (Nat.card (deck r.b)) r.b r.q := by
  let := r.b_reg.surj.connectedSpace r.b_hol.continuous
  refine ⟨r.b_reg,r.q_reg,Nat.card_pos,
    fun x => (Hull.ncard_cover r.b_reg.cover x).trans (Hull.card_deck r.b_reg).symm,r.comm,?_⟩
  intro x y e
  obtain ⟨γ,h,k⟩ := (Hoist.q_iff hq r x y).mp e
  exact ⟨γ,hn h,k⟩

theorem LiftConstruction.of_prerequisites [Hull] [Hoist] : LiftConstruction where
  compact r := ⟨(Hull.proper_cover r.b_reg.cover r.b_finite).isCompact_preimage isCompact_univ⟩
  yard hq r _ hn := CoverCosts.yard hq r hn
  piece hp hq hl r _ hn := by
    obtain ⟨M',t,h⟩ := CoverCosts.piece (CoverCosts.yard hq r hn) hp.toPresents hq hl
    exact ⟨M',t,h,Mesh.Threads.realizes h.presents hp (fun a => (h.link.neg a).symm)
      (h.link.closed hp.closed) h.sheets.lifts.eq r.b_hol r.b_reg.cover.isLocalHomeomorph⟩

/-! ## The two closed-cost conventions -/

variable [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  {ρ : deck q →* (X ≃ᵢ X)}

section

omit [IsSurface S] [IsSurface U] in
private lemma ofHold (g : TrivializationCostLaw ρ) {f} (hf : Equivariant ρ f) (hh : Hold f) :
    Eligible ρ f := g.trivializer.elim fun v => ⟨v, g.compact hf hh v⟩

variable [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X] [FieldRecovery.Course.{u}]

private lemma capCost (c : Cap S) {F : c.X → X} (hf : Hold F) :
    cost (F ∘ c.ι) = cost F := by
  have d : ∀ᶠ x in cofinite, (c.ι ⁻¹' {x}).Finite ∧ (c.ι ⁻¹' {x}).ncard = 1 := by
    filter_upwards [show range c.ι ∈ cofinite from c.finite]
    rintro _ ⟨x,rfl⟩
    rw [show c.ι ⁻¹' {c.ι x} = {x} from Set.ext fun _ => c.embed.injective.eq_iff]
    exact ⟨finite_singleton _,ncard_singleton _⟩
  simpa using FieldRecovery.Course.pull c.hol d hf

variable [LiftConstruction]

private lemma roofEq (g : TrivializationCostLaw ρ)
    {f : U → X} (hf : Equivariant ρ f) (hh : Hold f)
    (r : Roof q) (hr : r.ψ.ker ≤ ρ.ker)
    {F : r.T → X} (hF : ∀ x, F (r.q x) = f x) :
    Hold F ∧ bounty ρ f = cost F / Nat.card (deck r.b) := by
  obtain ⟨_,_,hG⟩ := ofHold g hf hh
  obtain ⟨H,hH,e,k⟩ := g.roof hf hG r hr
  have eq : F = H ∘ r.cap.ι :=
    funext (r.q_reg.surj.forall.mpr fun x => (hF x).trans (e x).symm)
  let := LiftConstruction.compact r
  rw [eq,capCost _ hH,k]
  exact ⟨hH.comp_hol r.cap.hol, (Redeems.ofCargo g ⟨_, hr⟩).agrees hf hG⟩

private lemma bridge [Tablet.{u}] [Sealed.{u,u}] [Satin.{u}] [Wash.{u}]
    (h : RegularMonodromy ρ) (g : TrivializationCostLaw ρ)
    (r : Roof q) (hr : r.ψ.ker ≤ ρ.ker) :
    MonodromyEnergyLaw ρ where
  cargo := g
  small := ⟨r,hr⟩
  agrees := fun hf _ _ hv => (Redeems.ofCargo g ⟨_, hr⟩).agrees hf hv
  descend := fun hf s hs => (LiftConstruction.yard h.reg s hs).descend le_rfl hf
  roof := fun hf hh s hs _ hF => roofEq g hf hh s hs hF
  mesh := by
    intro f hf _ _ _ _ _ _ hp hl _ lip _ hb hi
    let := LiftConstruction.compact r
    obtain ⟨M',t,p,m⟩ := LiftConstruction.piece hp h.reg hl r hr
    obtain ⟨F,hF⟩ := p.toYard.descend le_rfl hf
    have tall := p.tall m
    have hh : Hold f :=
      (show F ∘ r.q = f from funext hF) ▸
        (Satin.hold m F (tall.lip hf hF lip)).comp_hol r.q_hol
    obtain ⟨fin,eq⟩ := tall.charge hf hF lip hb hi
    rw [(roofEq g hf hh r hr hF).2, ENNReal.toReal_div, eq, ENNReal.toReal_natCast]
    have hd := tall.pos
    exact ⟨hh,ENNReal.div_ne_top fin (by positivity), mul_div_cancel_left₀ _ (by positivity)⟩
  smooth := by
    intro _ _ f hf lip B hb hi
    let := LiftConstruction.compact r
    borelize r.T
    have y := LiftConstruction.yard h.reg r hr
    obtain ⟨F,hF⟩ := y.descend le_rfl hf
    have eq : f = F ∘ r.q := (funext hF).symm
    have l : Lip F :=
      Lip.descend (eq ▸ lip) r.q_hol r.q_reg.cover.isLocalHomeomorph r.q_reg.surj
    have bills := Wash.bills hb.toLocal
    obtain ⟨hp,b⟩ := bills.hasPaste h.reg h.hol hi hf lip
    have e := (Glass.descend r.q_reg.cover.isLocalHomeomorph r.q_reg.surj
      r.b_reg.cover.isLocalHomeomorph (funext r.comm).symm y.pos
      (fun x => by rw [← y.card x]; exact (r.b_finite x).cast_ncard_eq.symm)
      hp r.q_hol F eq (bills.hasPasteId l).1).1
    rw [hb.closed F l, ← (roofEq g hf lip.hold r hr hF).2] at e
    rw [← e]
    exact ⟨measure_ne_top _ _,rfl⟩

end

theorem Bounty.of_prerequisites
    [Tablet.{u}] [Sealed.{u,u}] [Satin.{u}] [Wash.{u}]
    [Hoist] [LiftConstruction] [FieldRecovery.Course.{u}] [Cargo.{u}] :
    Bounty.{u} where
  law h := by
    have g := Cargo.law h.reg h.hol Hoist.cap_id h.w h.fin
    obtain ⟨r,hr⟩ := Hoist.small_roof h.reg h.hol Hoist.cap_id _ h.index
    exact bridge h g r hr

end

/-! ## Disk families -/

section

variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  {X : Type u} [MetricSpace X]
  {D : Set ℂ} {F : ℂ → U → X}

lemma DiskVariation.lip (hl : DiskVariation D F) {z} (hz : z ∈ D) :
    Lip (F z) := by
  intro t w hw
  obtain ⟨L,V,hV,h⟩ := hl t w hw
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,h z hz⟩

-- Same distance calculation as loopLip_iff.
lemma DiskVariation.bundle (hl : DiskVariation D F)
    {K : Type} [TopologicalSpace K] [CompactSpace K]
    {a : U → C(K, X)}
    (ha : ∀ k, ∃ z ∈ D, ∀ x, a x k = F z x) :
    Lip a := by
  intro t w hw
  obtain ⟨L,V,hV,h⟩ := hl t w hw
  refine ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (ContinuousMap.dist_le (by positivity)).mpr fun k => ?_⟩
  obtain ⟨z,hz,e⟩ := ha k
  simp only [Function.comp_apply,e]
  exact (h z hz).dist_le_mul _ hx _ hy

end

-- As in hasSubmean_of_rings.
theorem DiskSubmean.of_prerequisites : DiskSubmean.{u} where
  mesh h _ _ hr _ hw _ hf := by
    obtain ⟨a,ha,_,e,c⟩ := rings
      (good := fun f => Equivariant _ f ∧ FaceLip _ (branchFace f _)) hr.le hw hf
    have m := h.mean a (fun z => (ha z).1) (loopLip_iff.mpr fun z => (ha z).2)
    simp_rw [e, c] at m
    exact ⟨m.1,m.2⟩
  smooth h o r hr F hw hl hf := by
    obtain ⟨a,ha,_,e,c⟩ := rings
      (good := fun f => ∃ z ∈ closedBall o r, ∀ x, f x = F z x)
      hr.le hw (fun z hz => ⟨z,hz,fun _ => rfl⟩)
    have m := h.mean a (fun k => by
      obtain ⟨z,hz,hk⟩ := ha k
      simpa only [hk] using hf z hz)
      (hl.bundle ha)
    simp_rw [e,c] at m
    exact ⟨m.1,m.2⟩
  holder hf := hf.hold
  family := by
    intro U _ _ X _ D _ F
    refine ⟨fun h _ hz => h.lip hz,fun hc => ?_⟩
    let a (x : U) : C(D, X) := ⟨_,(hc x).domRestrict⟩
    refine ⟨a,fun _ _ => rfl, fun h => h.bundle (fun z => ⟨z,z.2,fun _ => rfl⟩),?_⟩
    intro h t w hw
    obtain ⟨L,V,hV,l⟩ := h.exists_local t hw
    exact ⟨L,V,hV,fun z hz =>
      LipschitzOnWith.of_dist_le_mul fun _ hx _ hy =>
      (ContinuousMap.dist_apply_le_dist (⟨z,hz⟩ : D)).trans (l.dist_le_mul _ hx _ hy)⟩

private lemma RealMean.submean {o : ℂ} {r : ℝ} {f : ℂ → ℝ} {j : ℂ → ℝ≥0∞}
    (h : RealMean o r f) (hr : 0 < r)
    (k : ∀ z ∈ closedBall o r, j z ≠ ⊤ ∧ (j z).toReal = f z) :
    SubmeanAt o r j := by
  have e (z : Circle) := (k (o + r * (z : ℂ))
    (by simp [mem_closedBall,dist_eq_norm,abs_of_pos hr])).2
  refine ⟨fun z hz => (k z hz).1,?_,?_⟩
  · simp_rw [e]
    exact h.integrable
  rw [(k o (mem_closedBall_self hr.le)).2]
  simp_rw [e]
  exact h.le

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]

private lemma ordinary [Blue] (sp : DiskSubmean.{u})
    {J : (S → X) → ℝ≥0∞} (h : TwoLaws J) :
    SubmeanOnDisks (fun _ => True) J := by
  intro o r hr F hw hl _
  obtain ⟨_,_,_,_,_,b⟩ := Blue.get (univ : Set (Tile S)) (by
    intro x
    obtain ⟨t,ht,rfl⟩ := Tile.exists_center x
    exact ⟨t,trivial,t.map_source ht⟩)
  obtain ⟨a,ha,l⟩ := (sp.family F).2 (fun x => (hw x).continuousOn)
  obtain ⟨L,m⟩ := (b.lip_iff a).mp (l.mp hl)
  refine ⟨h.submean b.realizes L o r hr F hw ?_,fun _ hz => hl.lip hz⟩
  intro z hz i
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    have d := (ContinuousMap.dist_apply_le_dist (⟨z,hz⟩ : closedBall o r)).trans
      ((m i).dist_le_mul x hx y hy)
    simpa only [Function.comp_apply,ha] using d

-- Keep LiftConstruction premise (lock; also still a prerequisite via Bounty).
theorem SmoothSubmean.of_prerequisites
    [ClosedConvexity.{u}] [LiftConstruction] [Blue] [Bounty.{u}] [GateAmplification.{u}] [Gleam.{u}]
    (sp : DiskSubmean.{u}) (d : CoverIndependence.{u}) :
    SmoothSubmean.{u} where
  ordinary := ⟨CoverCosts.ordinary sp ClosedConvexity.both.1,
    fun n hn => CoverCosts.ordinary sp (ClosedConvexity.both.2 n hn)⟩
  finite := by
    intro S _ _ _ _ U _ _ _ q _ _ _ _ _ _ _ _ ρ h
    have g := Bounty.law h
    obtain ⟨B,hb,hi⟩ := d.invariant h.w h.fin
    have braid : Braid B ρ := ⟨h.w,hi⟩
    have glow := GateAmplification.glows h.reg h.fin hb braid
    refine ⟨?_,?_,?_⟩
    · intro f k hf hk
      obtain ⟨good,curve⟩ := (Redeems.ofCargo g.cargo g.small).convex f k
        ⟨hf.1, ofHold g.cargo hf.1 hf.2⟩ ⟨hk.1, ofHold g.cargo hk.1 hk.2⟩
      exact ⟨fun t => ⟨(good t).1,hf.2.chord_fixed hk.2 t⟩,curve⟩
    · intro _ _ _ _ _ _ hp hl L o r hr F hw hf
      exact (sp.mesh (glow hp.closed hp.smooth hp.toPresents hl) hr hw hf).submean hr
        (fun z hz => (g.mesh (hf z hz).1 hp hl (hf z hz).2 hb hi).2)
    · borelize S
      intro o r hr F hw hl hf
      have m := sp.smooth (Gleam.smooth h.reg h.hol hb braid glow) hr hw hl hf
      refine ⟨m.submean hr ?_,fun _ hz => hl.lip hz⟩
      intro z hz
      obtain ⟨fin,e⟩ := g.smooth (hf z hz) (hl.lip hz) hb hi
      exact ⟨fin,congrArg ENNReal.toReal e⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
