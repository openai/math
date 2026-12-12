module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.RawComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws

/-!
# Meromorphic transport for completed data

Finishing `Passage.raw_bound`. For the graph fee formula we want
points on a venue. Use a simultaneous amplified raw realization
(`Delta.island`) and that passages themselves amplify along
any spectator register (`Passage.berth`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Set Filter Topology
open scoped Kronecker

universe u

/-- Wide-cut positivity formula (only ≤ needed). -/
class CompletionRestriction : Prop where
  depth
    {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {X : ThermalReg W.thermalScale}
    {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y] [DiskSpace Y]
    [Nonempty Y] {loc : Y → Cell W X} {R : ℝ}
    (hr : 0 < R) (v : Venue loc R)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {P : I → Port S} (hp : Legal P)
    {s : MeromorphicJets.Seed S I} (hs : s.Good P) (a : I → Y)
    (b : ℝ) :
    ∃ n, Sized W.thermalScale n ∧ b < widthOf W.thermalScale n ∧
      (let z := wave n (loc ∘ a)
       2 * Real.pi * dLeak (feeBulk X) z z (graphAmp P s X n) ≤ fee P a)

section
variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
variable [Sound] [HasCellAction] [Stabilize.{1,1}]
variable {J S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {g : X ⇝ X}

namespace Delta

/-- Data lifted to sheets in Delta. -/
def sail (U V : J → X ⇝ X) (x y : Delta W X) (j : J ⊕ J) : Delta W X :=
  ⟨lifted U V x.val y.val j, by
    cases j with
    | inl _ => exact x.ample.gate _
    | inr _ => exact y.ample.gate _⟩

lemma tendsto_sail (U V : J → X ⇝ X) {K : Type*} {l : Filter K} {x y : Delta W X}
    {p q : K → Delta W X} (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 y)) :
    Tendsto (fun k => sail U V (p k) (q k)) l (𝓝 (sail U V x y)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_subtype_rng.mpr ?_
  cases j with
  | inl j => exact ((isometry_run (U j)).continuous.tendsto _).comp (tendsto_subtype_rng.mp hp)
  | inr j => exact ((isometry_run (V j)).continuous.tendsto _).comp (tendsto_subtype_rng.mp hq)

end Delta

lemma Rotates.origin (h : Rotates g) : run g (sOrigin W X) = sOrigin W X := by
  have e : run g (cellO W X) = cellO W X := by
    have g' : g = MatrixIso.unitary X g.mat h := MatrixIso.ext rfl
    rw [g']
    exact MatrixIso.run_unitary_base (Cell W) g.mat h
  rw [sOrigin, ← Stable.pure_run, e]

lemma Rotates.strip (h : Rotates g) {R : ℝ} {x : LocusState W X}
    (hx : Strip x (sOrigin W X) R) :
    Strip (run g x) (sOrigin W X) R := by
  rw [← h.origin, LatticeAction.strip_run]
  exact hx

variable [HasInterchange] [Window.Supports]
variable [IsSurface S] [CompactSpace S]

lemma Hosted.fee_eq [PureTargets.{1}] [Spring.{u,1}]
    [Finite J] {P : J → Port S} (hp : Legal P)
    {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y] [Nonempty Y]
    {loc : Y → LocusState W X} (h : Hosted loc)
    (a : J → Y) :
    fee P (h.land ∘ a) = fee P a := by
  have d (x y : Y) : dist (h.land x) (h.land y) = 1 * dist x y := by
    rw [one_mul, h.iso_land.dist_eq]
  let := h.disk
  let := Spring.pure h.map_land zero_lt_one d
  rw [Spring.scale h.map_land d hp, one_pow, one_mul]

variable [PureTargets.{1}] [Spring.{1,1}]

lemma Delta.Island.fee_eq {R : ℝ} (j : Delta.Island W X R)
    [Finite J] {P : J → Port S} (hp : Legal P) (a : J → j.land) :
    fee P (fun i => (a i).val) = fee P a :=
  Hosted.fee_eq hp (loc := fun x : j.land => x.val.val)
    ⟨fun x => x.val.ample, Isometry.of_dist_eq fun _ _ => rfl, hosted.wMap.comp j.wMap⟩ a

variable [MeromorphicJets.Streams] [CompletionRestriction]
variable [Finite J] [Nonempty J] {P : J ⊕ J → Port S}
  {U V : J → X ⇝ X} {l m : ι → ℕ+} {T : TransferMatrix X l m}

namespace Passage
open Delta

lemma of_bank (h : Passage P U V T) {R : ℝ} (hr : 0 < R)
    {x y : Delta W X} (hx : x ∈ bank W X R) (hy : y ∈ bank W X R) :
    2 * Real.pi * widthOf W.thermalScale m *
      sLeak (x.val ⊠ sOrigin W _) (y.val ⊠ sOrigin W _) T ≤
      fee P (sail U V x y) / Nat.card J := by
  -- choose common island
  let a := sail U V x y
  have sub : insert x (insert y (range a)) ⊆ bank W X R := by
    refine insert_subset hx (insert_subset hy ?_)
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact (h.input i).strip hx
    | inr i => exact (h.output i).strip hy
  obtain ⟨j,hj⟩ := island hr.le (((finite_range a).insert y).insert x).isSeparable sub
  obtain ⟨xj,yj,aj⟩ := (show x ∈ j.land ∧ y ∈ j.land ∧ range a ⊆ j.land from by
    simpa only [insert_subset_iff] using hj)
  -- endpoints in raw
  let a' : J ⊕ J → j.land := fun i => ⟨a i, aj ⟨i,rfl⟩⟩
  let x' := j.loc ⟨x,xj⟩
  let y' := j.loc ⟨y,yj⟩
  have sx : Seat j.D x.val x' := j.seat ⟨x,xj⟩
  have sy : Seat j.D y.val y' := j.seat ⟨y,yj⟩
  have e : j.loc ∘ a' = lifted (fun i => U i ⨷ idG) (fun i => V i ⨷ idG) x' y' := by
    funext i
    apply (j.seat (a' i)).unique
    cases i with
    | inl i => exact sx.gate (U i)
    | inr i => exact sy.gate (V i)
  -- amplify
  classical
  let := Fintype.ofFinite J
  have f : fee P (sail U V x y) = fee P a' := j.fee_eq h.legal a'
  rw [f, ← h.easy.sLeak_berth x.ample y.ample j.D, ← sx, ← sy]
  unfold sOrigin
  rw [← Stable.pure_pack, ← Stable.pure_pack, (h.berth j.D).easy.sLeak_pure]
  obtain ⟨s, hs⟩ := MeromorphicJets.Streams.exists_good h.legal
  refine (h.berth j.D).raw_bound hs _ _ _ fun b => ?_
  rw [← e]
  exact CompletionRestriction.depth hr j.venue h.legal hs a' b

variable [Charge.{1}]

lemma of_delta (h : Passage P U V T) (x y : Delta W X) :
    2 * Real.pi * widthOf W.thermalScale m *
      sLeak (x.val ⊠ sOrigin W _) (y.val ⊠ sOrigin W _) T ≤
      fee P (sail U V x y) / Nat.card J := by
  have t (z : Delta W X) R :
      Tendsto (fun r => (visor z r).val ⊠ sOrigin W R) atTop (𝓝 (z.val ⊠ sOrigin W R)) :=
    ((isometry_pack_right _).continuous.tendsto _).comp
      (tendsto_subtype_rng.mp (tendsto_visor z))
  have g := h.easy.sLeak_tendsto (tu := t x _) (tv := t y _)
    (x.ample.pad _) (y.ample.pad _)
    (fun r => (visor x r).ample.pad _) (fun r => (visor y r).ample.pad _)
  have f := (Charge.for_fee h.legal (Delta W X)).continuous
  exact le_of_tendsto_of_tendsto (g.const_mul _)
    (((f.tendsto _).comp (tendsto_sail U V (tendsto_visor x) (tendsto_visor y))).div_const _)
    ((eventually_gt_atTop 0).mono (fun _ hr =>
      h.of_bank hr (visor_mem x hr.le) (visor_mem y hr.le)))

variable [Spring.{u,1}]

lemma of_hosted (h : Passage P U V T)
    {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
    {loc : Y → LocusState W X} (host : Hosted loc)
    {x y : LocusState W X} (hx : Ample x) (hy : Ample y)
    {a : J ⊕ J → Y} (ha : loc ∘ a = lifted U V x y) :
    2 * Real.pi * widthOf W.thermalScale m *
      sLeak (x ⊠ sOrigin W _) (y ⊠ sOrigin W _) T ≤
      fee P a / Nat.card J := by
  have : Nonempty Y := ⟨a (Sum.inl (Classical.arbitrary J))⟩
  have e : host.land ∘ a = sail U V ⟨x,hx⟩ ⟨y,hy⟩ := by
    funext i; exact Subtype.ext (congrFun ha i)
  rw [← host.fee_eq h.legal, e]
  exact h.of_delta ⟨x,hx⟩ ⟨y,hy⟩

lemma ferries (h : Passage P U V T) : TransportRule.{u} (W := W) P U V T where
  pos := h.right.pos
  width := h.right.tendsto
  easy := h.easy
  bound host _ _ hx hy _ ha := h.of_hosted host hx hy ha
  amplify host _ _ hx hy _ ha := by
    rw [h.easy.sLeak_modes hx hy]
    exact (h.berth _).of_hosted host hx hy ha

end Passage
end

theorem Ferry.of_prerequisites :
    PureTargets.{1} → Spring.{1,1} → MeromorphicJets.Streams → CompletionRestriction → Charge.{1} →
    Spring.{u,1} → Ferry.{u} :=
  fun _ _ _ _ _ _ => ⟨PureTargets.stock.{1}, fun h => h.ferries⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
