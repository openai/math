module

public import OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Specialization
public import OAI.NumberTheory.Transcendence.Groups.Structure.ScalarAction
import OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Descent
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.AlgebraicLift
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Completing detection by analytic continuation and a translation

Detecting operators from flag germs, given monodromy richness.
Used for *Arithmetic estimates* Lemma 8.7. Inspired closely by
`OAI.NumberTheory.Transcendence.IteratedPeriods.Seed.Detection` (uses its rigidity theorem,
adapts code from `Proof`); also adapts code of
`OAI.NumberTheory.Transcendence.IteratedPeriods.G.Joint.Generic` (interior_cut).
Builds on `MarkedSystems` pervasively. See also `MarkedSystems.FormalFlags.FlashProof`
(including for a chart-filter argument).

We work in Betti coordinates on a Panel. Intrinsic propagation
would also be possible; we will have enough monodromy already on
a single principal-open chart.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Depth

open MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Groups Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence.IteratedPeriods

/-! ## Analytic continuation -/

def PropagatesAlongPaths {T : Type} [TopologicalSpace T] (U : Set T) (P : T → Prop) : Prop :=
  let G x := ∀ᶠ y in 𝓝[U] x, P y
  ∀ x ∈ U, (∃ᶠ y in 𝓝[U] x, G y) → G x

lemma PropagatesAlongPaths.persist {T : Type} [TopologicalSpace T] {U : Set T} {P : T → Prop}
    (h : PropagatesAlongPaths U P) {x y} (e : JoinedIn U x y) :
    (∀ᶠ z in 𝓝[U] x, P z) → ∀ᶠ z in 𝓝[U] y, P z := by
  let G (x : U) := ∀ᶠ z in 𝓝[U] x.val, P z
  have loc : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have a : ∀ᶠ y in 𝓝[U] x.val, (∀ᶠ z in 𝓝[U] y, P z) = G x := by
      by_cases hx : G x
      · filter_upwards [eventually_eventually_nhdsWithin.2 hx]
        exact fun _ hy => propext (iff_of_true hy hx)
      · filter_upwards [not_frequently.mp (mt (h x.val x.property) hx)]
        exact fun _ hy => propext (iff_of_false hy hx)
    rw [nhdsWithin_eq_map_subtype_coe x.property] at a
    exact eventually_map.mp a
  obtain ⟨p,m⟩ := e
  have t := (loc.comp_continuous (p.continuous.subtype_mk m)).apply_eq_of_preconnectedSpace
    0 1
  simp [G] at t
  exact t.mp

lemma through_zero {T : Type} [TopologicalSpace T] {P : T → Prop}
    {σ : Type} [Fintype σ] {U : Set T} {x : T} {q : (σ → ℂ) → T} {i : σ → ℂ}
    (hq : 𝓝[U] x = Filter.map q (𝓝 i)) (hc : ∀ᶠ y in 𝓝 i, ContinuousAt q y)
    (m : ∃ᶠ y in 𝓝[U] x, ∀ᶠ z in 𝓝[U] y, P z)
    {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
    {f : (σ → ℂ) → L} (hf : AnalyticAt ℂ f i)
    (he : ∀ᶠ y in 𝓝 i, P (q y) ↔ f y = 0) :
    ∀ᶠ z in 𝓝[U] x, P z := by
  have a : ∀ᶠ y in 𝓝 i, q y ∈ U :=
    eventually_map.mp (by rw [←hq]; exact self_mem_nhdsWithin)
  obtain ⟨u, ⟨o,b,c⟩, g⟩ :=
    (LocallyConnectedSpace.open_connected_basis i).mem_iff.mp
      ((hc.and a).and (hf.eventually_analyticAt.and he))
  have an : AnalyticOnNhd ℂ f u := fun _ hy => (g hy).2.1
  rw [hq, frequently_map] at m
  obtain ⟨w,k,bw⟩ := (m.and_eventually (o.mem_nhds b)).exists
  have t : Tendsto q (𝓝 w) (𝓝[U] (q w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(g bw).1.1, (o.eventually_mem bw).mono fun _ hy => (g hy).1.2⟩
  have n : f =ᶠ[𝓝 w] 0 := by
    filter_upwards [t.eventually k, o.mem_nhds bw] with y h my
    exact (g my).2.2.mp h
  rw [hq, eventually_map]
  filter_upwards [o.mem_nhds b] with y my
  exact (g my).2.2.mpr (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero c.isPreconnected bw n my)

lemma projector {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : X → Fil E} {z : X} (h : Horizontal F z) (j : ℤ) :
    ∃ P : X → E →L[ℂ] E, AnalyticAt ℂ P z ∧
      ∀ᶠ t in 𝓝 z, (∀ v, P t v ∈ F t j) ∧ ∀ v ∈ F t j, P t v = v := by
  obtain ⟨g, ag, -, ai, hm⟩ := Horizontal.hasAnalyticTrivialization h j
  obtain ⟨S,c⟩ := (F z j).exists_isCompl
  let p := ((F z j).projection S c).toContinuousLinearMap
  refine ⟨fun t => g t * (p * Ring.inverse (g t)), ag.mul (analyticAt_const.mul ai), ?_⟩
  filter_upwards [hm] with t ht
  rw [← ht.2]
  simp only [mul_apply_eq_comp]
  refine ⟨fun v => ⟨_, ((F z j).projectionOnto S c _).property, rfl⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  change g t (p ((Ring.inverse (g t) * g t) v)) = g t v
  rw [Ring.inverse_mul_cancel _ ht.1]
  exact congrArg (g t) (Submodule.projection_apply_left c ⟨v,hv⟩)

variable {p : ℕ} [Fact p.Prime] {H J : Hall} {σ : Type}
  {e v : Type} [DecidableEq e] [Fintype e] [DecidableEq v] [Fintype v]
  {f : Pass J H}

def flow (E : Panel p J e) (y : J.Mark) : Fil (e → ℂ) :=
  (E.fiber y).F

lemma exists_horizontal_chart [Fintype σ] {E : Panel p J e} (h : E.Sound) {t : σ → J.A}
    (r : Cover f t) {x} (hx : x ∈ lands f) :
    ∃ q : (σ → ℂ) → J.Mark,
      𝓝[lands f] x = Filter.map q (𝓝 0) ∧
      (∀ᶠ y in 𝓝 0, ContinuousAt q y) ∧ Horizontal (flow E ∘ q) 0 := by
  let B : Patch σ f.toHom := { coord := t, et := r.etale }
  obtain ⟨q,c⟩ := B.exists_chart x
  have m : B.fiber x = lands f := by
    change _ = _ at hx
    simp [Patch.fiber, lands, hx]
  have a := c.near_zero.self_of_nhds
  refine ⟨q, ?_, c.near_zero.mono (fun _ hy => hy.1),
    h.horizontal q 0 a.1 a.2.2.2⟩
  rw [← m]
  apply le_antisymm
  · -- cf. Chart.eventually
    have tc : Continuous (B.diff x) := (continuous_view B.coord).sub continuous_const
    have td : Tendsto (B.diff x) (𝓝[B.fiber x] x) (𝓝 0) := by
      rw [← show B.diff x x = 0 from sub_self (view B.coord x)]
      exact tc.continuousWithinAt
    intro s hs
    rw [mem_map] at hs
    filter_upwards [c.near_point, td.eventually hs] with y ey hy
    exact ey ▸ (show q _ ∈ s from hy)
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨by rw [← c.center]; exact a.1, c.near_zero.mono fun _ hy => hy.2.1⟩

variable {E : Panel p J e} {x : J.Mark} {t : σ → J.A}

lemma propagates_mem_flag [Finite σ] (h : E.Sound) (r : Cover f t) (a : e → ℂ) (i : ℤ) :
    PropagatesAlongPaths (lands f) (fun y => a ∈ flow E y i) := by
  have := Fintype.ofFinite σ
  intro x hx m
  obtain ⟨q,b,c,d⟩ := exists_horizontal_chart h r hx
  obtain ⟨p,ap,k⟩ := projector d i
  have an : AnalyticAt ℂ (fun y => p y a - a) 0 :=
    (((ContinuousLinearMap.apply ℂ (e → ℂ) a).analyticAt _).comp ap).sub analyticAt_const
  apply through_zero b c m an
  filter_upwards [k] with y hy
  rw [sub_eq_zero]
  exact ⟨hy.2 a, fun t => t ▸ hy.1 a⟩

def Passes (E : Panel p J e) (M : Matrix e e ℂ) (i j : ℤ) (y : J.Mark) : Prop :=
  ∀ a ∈ flow E y i, M *ᵥ a ∈ flow E y j

lemma propagates_flag_test [Finite σ] (h : E.Sound) (r : Cover f t) (M : Matrix e e ℂ)
    (i j : ℤ) :
    PropagatesAlongPaths (lands f) (Passes E M i j) := by
  have := Fintype.ofFinite σ
  intro x hx m
  obtain ⟨q,b,c,d⟩ := exists_horizontal_chart h r hx
  obtain ⟨p,ap,k⟩ := projector d i
  obtain ⟨s,as',l⟩ := projector d j
  let u := M.mulVecLin.toContinuousLinearMap
  have a : AnalyticAt ℂ (fun t => (s t - 1) * (u * p t)) 0 :=
    (as'.sub analyticAt_const).mul (analyticAt_const.mul ap)
  apply through_zero b c m a
  filter_upwards [k, l] with y hk hl
  rw [ContinuousLinearMap.ext_iff]
  change (∀ z ∈ _, u z ∈ _) ↔ ∀ z, s y (u (p y z)) - u (p y z) = 0
  simp only [sub_eq_zero]
  refine ⟨fun h z => hl.2 _ (h _ (hk.1 z)), fun h z hz => ?_⟩
  rw [← hk.2 z hz, ← h]
  exact hl.1 _

/-- Monodromies traced out along the parameter fiber. -/
@[expose] public def FiberMonodromyImage (E : Panel p J e) (f : Pass J H) (x : J.Mark) :
    Set (GL e ℂ) :=
  {g | ∃ (y : J.Mark) (eq : J.loc y = J.loc x),
    JoinedIn (lands f) x y ∧ GeneralLinearGroup.map (algebraMap ℚ ℂ) (E.shift y x eq) = g}

lemma deck {g} (hg : g ∈ FiberMonodromyImage E f x) :
    ∃ d : J.Mark → J.Mark,
      JoinedIn (lands f) x (d x) ∧ Tendsto d (𝓝[lands f] x) (𝓝[lands f] (d x)) ∧
      (∀ z i a, a ∈ flow E (d z) i → g.val *ᵥ a ∈ flow E z i) ∧
      (∀ z i a, a ∈ flow E z i → g⁻¹.val *ᵥ a ∈ flow E (d z) i) := by
  obtain ⟨y, e, pth, rfl⟩ := hg
  obtain ⟨d, de, rfl⟩ := (Hom.id J).through x y e.symm
  have b z : J.loc (d.lift z) = J.loc z := by rw [d.loc_lift, de]; rfl
  have shift z : E.shift _ _ (b x) = E.shift _ _ (b z) :=
    E.shift_eq d.lift (.id _) b x z
  refine ⟨d.lift,pth, ?_, ?_, ?_⟩
  · exact d.lift.continuous.continuousWithinAt.tendsto_nhdsWithin fun z hz =>
      show f.pt (J.loc (d.lift z)) = H.a by rw [b]; exact hz
  · intro z i a ha
    rw [shift z]
    exact (E.morph _ _ (b z)).map_F i ⟨a,ha,rfl⟩
  · intro z i a ha
    rw [shift z, ← map_inv, ← E.shift_symm]
    exact (E.morph _ _ (b z).symm).map_F i ⟨a,ha,rfl⟩

/-! ## Detection via the rigidity test -/

open Groups.ScalarAction

def crossings (E : Panel p J e) (f : Pass J H) (x : J.Mark) (i : ℤ) :
    Submodule ℂ (e → ℂ) where
  carrier := {a | ∀ᶠ y in 𝓝[lands f] x, a ∈ flow E y i}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact .of_forall fun y => (flow E y i).zero_mem
  add_mem' a b := by
    rw [Set.mem_ofPred_eq] at a b ⊢
    exact (a.and b).mono fun y hy => (flow E y i).add_mem hy.1 hy.2
  smul_mem' c _ a := by
    rw [Set.mem_ofPred_eq] at a ⊢
    exact a.mono fun y hy => (flow E y i).smul_mem _ hy

def test (E : Panel p J e) (f : Pass J H) (x : J.Mark) (i j : ℤ) :
    Submodule ℂ (Matrix e e ℂ) where
  carrier := {M | ∀ᶠ y in 𝓝[lands f] x, Passes E M i j y}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact .of_forall fun _ _ _ => by simp
  add_mem' a b := by
    rw [Set.mem_ofPred_eq] at a b ⊢
    filter_upwards [a,b] with y ha hb v hv
    rw [add_mulVec]; exact (flow E y j).add_mem (ha v hv) (hb v hv)
  smul_mem' c _ a := by
    rw [Set.mem_ofPred_eq] at a ⊢
    filter_upwards [a] with y hy v hv
    rw [smul_mulVec]; exact (flow E y j).smul_mem _ (hy v hv)

variable [Finite σ] {V : Panel p H v}

lemma sep (r : Cover f t) (hx : x ∈ lands f) (h : E.Sound)
    {N} (k : IsRigiditySubspace (FiberMonodromyImage E f x) N)
    {i} (bright : ¬ N ≤ flow E x i) (a)
    (ha : ∀ᶠ y in 𝓝[lands f] x, a ∈ flow E y i) : a = 0 := by
  by_contra na
  have inn : N ≤ crossings E f x i := by
    refine k.essential _ (fun z => na (z.le (show a ∈ crossings E f x i from ha))) ?_
    intro g hg b hb
    obtain ⟨d,j,t,dock,-⟩ := deck hg
    have a := t.eventually ((propagates_mem_flag h r b i).persist j hb)
    change ∀ᶠ y in 𝓝[lands f] x, g.val *ᵥ b ∈ flow E y i
    exact a.mono fun y hy => dock y _ _ hy
  exact bright fun b hb => (show ∀ᶠ y in 𝓝[lands f] x, b ∈ flow E y i from inn hb).self_of_nhdsWithin hx

local notation Q "↓" => Matrix.mulVecLin (Matrix.map Q (algebraMap ℚ ℂ))

lemma tests (r : Cover f t) (hx : x ∈ lands f) (h : E.Sound)
    (π : E.Map (V.pull f))
    (k : IsRigiditySubspace (FiberMonodromyImage E f x) (LinearMap.ker (π.β↓)))
    {i j} (bright : ¬ LinearMap.ker (π.β↓) ≤ flow E x j) (hij : j ≤ i) :
    StableOperatorSpace (FiberMonodromyImage E f x) (LinearMap.ker (π.β↓))
      ((flow V (f.lift x) i).comap (π.β↓))
      (test E f x i j) where
  id := by
    change ∀ᶠ y in 𝓝[lands f] x, Passes E 1 i j y
    exact .of_forall fun y a ha => by
      rw [one_mulVec]
      exact (E.fiber y).opposed.antiF hij ha
  conj g hg M hm := by
    obtain ⟨d,jd,t_d,fwd,bck⟩ := deck hg
    have a := t_d.eventually ((propagates_flag_test h r M i j).persist jd hm)
    change ∀ᶠ y in 𝓝[lands f] x, Passes E _ i j y
    filter_upwards [a] with y hy b hb
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact fwd _ _ _ (hy _ (bck _ _ _ hb))
  calibrate M hm kill a ha := by
    apply sep r hx h k bright
    change ∀ᶠ y in 𝓝[lands f] x, Passes E M i j y at hm
    filter_upwards [hm, GermConditions.eventually_lift f hx] with y hy eq
    have b : (π.β↓) a ∈ (flow E y i).map (π.β↓) := by
      change _ ∈ Submodule.map _ ((E.fiber y).F i)
      rw [(π.morph y).strictF]
      exact ⟨⟨a,rfl⟩, show _ ∈ flow V (f.lift y) i from eq.symm ▸ ha⟩
    obtain ⟨c,hc,p⟩ := b
    have k := kill (c-a) (LinearMap.mem_ker.mpr (by rw [map_sub, p, sub_self]))
    rw [mulVec_sub, sub_eq_zero] at k
    rw [← k]
    exact hy _ hc

/-- Detect at the complex parameter point `x`.
Only the fiber monodromy is required. -/
public theorem detectsFlagGerms_of_rigidity [StructureTheory] (r : Cover f t) (hx : x ∈ lands f) (h : E.Sound)
    (π : E.Map (V.pull f)) (sur : Function.Surjective (π.β↓))
    (k : IsRigiditySubspace (FiberMonodromyImage E f x) (LinearMap.ker (π.β↓)))
    (i : ℤ) (bright : ¬ LinearMap.ker (π.β↓) ≤ (E.fiber x).F (1-i))
    (full : ∀ y, (E.fiber y).F (-i) = ⊤) :
    Sniffs i E (π.β↓) (V.fiber (f.lift x)).F x (lands f) where
  full := .of_forall full
  separate := sep r hx h k bright
  scalar m hm d g comm ht := by
    obtain ⟨M,rfl⟩ := Matrix.toLin'.surjective d
    have p : M ∈ test E f x (1+m-i) (1-i) := by
      change ∀ᶠ y in 𝓝[lands f] x, Passes E M (1+m-i) (1-i) y
      filter_upwards [ht] with y hy a ha
      have t := hy _ _ ha
      rwa [show 1+m-i-m = 1-i by ring] at t
    have t := tests r hx h π k bright (show 1-i ≤ 1+m-i from by omega)
    by_cases small : ((flow V (f.lift x) (1+m-i)).comap (π.β↓)) ≤ LinearMap.ker (π.β↓)
    · refine ⟨0,fun b hb => ?_⟩
      obtain ⟨a,rfl⟩ := sur b
      rw [LinearMap.mem_ker.mp (small (x := a) hb), map_zero, smul_zero]
    obtain ⟨c,w⟩ := actsByScalar_of_not_le k t small M p
    refine ⟨c,fun b hb => ?_⟩
    obtain ⟨a,rfl⟩ := sur b
    rw [← comm, Matrix.toLin'_apply, w a hb, map_smul]

/-! ## Passing the parameter test to another cover -/

public theorem on_cover (r : Cover f t) (i : ℤ) (π : (e → ℂ) →ₗ[ℂ] (v → ℂ))
    (h : ∀ x ∈ lands f, Sniffs i E π (V.fiber (f.lift x)).F x (lands f))
    {H' J' : Hall} (b : Pass H' H) (hb : b.Anchored) (g : Pass J' J)
    {f' : Pass J' H'} (eq : f.comp g = b.comp f')
    (r' : Cover f' (g.ψ ∘ t)) (x) (hx : x ∈ lands f') :
    Sniffs i (E.pull g) π ((V.pull b).fiber (f'.lift x)).F x (lands f') := by
  have u : Set.MapsTo g.lift (lands f') (lands f) := by
    intro y (hy : f'.pt (J'.loc y) = H'.a)
    rw [lands,Set.mem_ofPred_eq, g.loc_lift]
    change (f.comp g).pt _ = _
    rw [eq]
    exact (congrArg b.pt hy).trans hb
  let w : lands f' → lands f := fun y => ⟨_,u y.property⟩
  let B : Patch σ f.toHom := ⟨_,r.etale⟩
  let B' : Patch σ f'.toHom := ⟨_,r'.etale⟩
  have v : IsLocalHomeomorph w := by
    refine IsLocalHomeomorph.of_comp ?_ (B.localHomeo H.a)
      ((g.lift.continuous.comp continuous_subtype_val).subtype_mk _)
    convert! B'.localHomeo H'.a using 1
    funext y i
    change J.loc (g.lift y.val) (t i) = _
    rw [g.loc_lift]
    rfl
  have m : 𝓝[lands f] (g.lift x) = Filter.map g.lift (𝓝[lands f'] x) := by
    rw [nhdsWithin_eq_map_subtype_coe hx, nhdsWithin_eq_map_subtype_coe (u hx),
      ← v.map_nhds_eq ⟨x,hx⟩, Filter.map_map, Filter.map_map]
    rfl
  change Sniffs _ _ _ (V.fiber ((b.comp f').lift x)).F _ _
  rw [← eq]
  let k := h _ (u hx)
  constructor
  · exact eventually_map.mp (m ▸ k.full)
  · intro a ha
    exact k.separate _ (by rw [m]; exact eventually_map.mpr ha)
  · intro l hl d g eqn hd
    exact k.scalar _ hl _ _ eqn (by rw [m]; exact eventually_map.mpr hd)

end OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Depth
