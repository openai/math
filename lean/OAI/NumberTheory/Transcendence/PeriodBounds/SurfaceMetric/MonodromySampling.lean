module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TrivializationCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverSampling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.FieldBoundsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter Function
open scoped Topology

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {U : Type} [TopologicalSpace U]
  {p : U → S}
  {X : Type u} [MetricSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}

namespace Buoyant

open EquivariantGeometry
open scoped ENNReal

variable {I : Type} {P : I → Port S} {c : Cap S}
  {R : I → Port c.X}

section Relay
variable {K : Type} {d : Cap T} {b : T → S}
  {Q : K → Port d.X} {σ : K → I}

lemma center (h : Relay d b P Q σ) (j : K) :
    ∃ t, (Q j).center = d.ι t ∧ b t = (P (σ j)).center :=
  h.disk j _ (mem_closedBall_self (Real.exp_pos _).le)

lemma sea (hr : Inlet c P R) {s} (hs : c.ι s ∈ ocean R) :
    s ∈ ocean P := by
  rw [mem_ocean] at *
  rintro i ⟨z, hz, rfl⟩
  exact hs i ⟨z, (hr.radius i).symm ▸ hz, hr.disk i z hz⟩

end Relay

variable [WSpace X] {v w : GeometricSystem ρ} {x : I → U} {a : I → X}

/-- The lift of the disk data to v, bundled. -/
structure Voyage (P : I → Port S) (x : I → U) (a : I → X) (v : GeometricSystem ρ) where
  K : Type
  [fin : Finite K]
  Q : K → Port v.cap.X
  σ : K → I
  d : K → X
  h : Send P x a v Q σ d

attribute [instance] Voyage.fin

section

variable (V : Voyage P x a v) {F : v.cap.X → X}

lemma Voyage.who (j) :
    ∃ t, (V.Q j).center = v.cap.ι t ∧ v.b t = (P (V.σ j)).center ∧
      V.d j = v.frame t (x (V.σ j)) (a (V.σ j)) := by
  obtain ⟨t, e, val⟩ := V.h.data j
  obtain ⟨t', e', b⟩ := center V.h.relay j
  exact ⟨t, e, v.cap.embed.injective (e'.symm.trans e) ▸ b, val⟩

lemma Voyage.value (hf : Filled V.Q V.d F) {i t} (ht : v.b t = (P i).center) :
    F (v.cap.ι t) = v.frame t (x i) (a i) := by
  obtain ⟨j, rfl, e⟩ := V.h.relay.complete _ _ ht
  obtain ⟨t', e', -, val⟩ := V.who j
  have eq := v.cap.embed.injective (e.symm.trans e')
  rw [← e, hf.eq j (V.Q j).center_mem_disk, val, eq]

lemma Voyage.low (hf : Filled V.Q V.d F) {t} (ht : t ∉ ocean V.Q) :
    F t ∈ range V.d := by
  obtain ⟨j, hj⟩ := not_forall_not.mp (mt mem_ocean.mpr ht)
  exact ⟨j, (hf.eq j hj).symm⟩

lemma Voyage.seas [Signal] (hr : Inlet c P R) {b} (hb : Prolong v.cap c v.b b) :
    b ⁻¹' ocean R = ocean V.Q :=
  (Signal.upgrade hb.hol hr.legal (hr.cover v.finite hb V.h.away)
    ((hr.relay hb).mp V.h.relay)).ocean

end

lemma depart [Signal] [Finite I] (x : I → U) (a : I → X)
    (hr : Inlet c P R) (away : ∀ i, Disjoint (P i).disk (branchValues v.b)) :
    Nonempty (Voyage P x a v) := by
  obtain ⟨b, hb, -⟩ := CoverCompactification.prolong v.finite.hol v.finite.proper v.cap c
  obtain ⟨Q, h, -⟩ := Signal.lift hb.hol hr.legal (hr.cover v.finite hb away)
  -- finite as e.g. SurfaceEnergy.FieldRecovery.Course
  have (i : I) : Finite {y // b y = (R i).center} :=
    ((hb.finiteHol v.finite).finite _).to_subtype
  have r := (hr.relay hb).mpr h.toDiskLifts
  choose t eq _ using center r
  refine ⟨⟨_, Q, Sigma.fst, fun j => v.frame (t j) (x j.1) (a j.1),
    away, r, fun j => ⟨_, eq j, rfl⟩⟩⟩

section Pull

variable [Signal] (V : Voyage P x a v) (W : Voyage P x a w)

lemma factor_seas (hr : Inlet c P R) (D : Factor v w) :
    D.cap ⁻¹' ocean W.Q = ocean V.Q := by
  obtain ⟨b, hb, -⟩ := CoverCompactification.prolong w.finite.hol w.finite.proper w.cap c
  rw [← W.seas hr hb, ← preimage_comp]
  apply V.seas hr
  exact ⟨hb.hol.comp D.prolong.hol, fun t => by rw [comp_apply, D.prolong.comm, hb.comm, D.comm],
    fun t h => D.prolong.clean _ (hb.clean _ h)⟩

variable [Space X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [Water.{u}]

lemma pulled (hr : Inlet c P R) (hx : ∀ i, p (x i) = (P i).center)
    (D : Factor v w) {G} (hg : Filled W.Q W.d G) :
    Filled V.Q V.d (fun t => D.g t (G (D.cap t))) := by
  have seas := factor_seas V W hr D
  let d (j : V.K) := G (D.cap (V.Q j).center)
  -- Untwisted: cf. argument of Filled.natural in DiskReturn.RealizableSubset.
  have hf : Filled V.Q d (G ∘ D.cap) := by
    have ct := hg.continuous.comp D.prolong.hol.continuous
    refine ⟨ct, ?_, hg.weakHarmonic.comp_hol (fun t _ => D.prolong.hol t)
      (fun _ h => seas.symm.subset h)⟩
    intro j
    have low : MapsTo (G ∘ D.cap) (V.Q j).disk (range W.d) :=
      fun _ h => W.low hg (fun o => mem_ocean.mp (seas.subset o) j h)
    exact fun _ hz => (V.h.relay.legal.sound j).preconnected.constant_of_mapsTo
      (finite_range _).isDiscrete ct.continuousOn low hz (V.Q j).center_mem_disk
  have eq : V.d = fun j => D.g (V.Q j).center (d j) := by
    funext j
    obtain ⟨t, ht, b, val⟩ := V.who j
    unfold d
    rw [val, ht, D.prolong.comm, W.value hg ((D.comm t).trans b),
      ← D.gauge _ _ (b.trans (hx _).symm)]
    rfl
  rw [eq]
  exact (Water.supply V.h.relay.legal X).twist hf (D.lc.comp _) D.maps

end Pull

variable [ChartedSpace ℂ U] {r : Roof p}

/-! ## Translate to and from canonical frames on roofs -/

def Codes (x : I → U) (a : I → X) (ρ : deck p →* (X ≃ᵢ X))
    (r : Roof p) {K : Type} (Q : K → Port r.cap.X) (σ : K → I) (d : K → X) :=
  ∀ j, ∃ γ : deck p, (Q j).center = r.cap.ι (r.q (γ.val (x (σ j)))) ∧
    d j = ρ γ (a (σ j))

lemma away (br : Berth ρ r) (P : I → Port S) (i) :
    Disjoint (P i).disk (branchValues br.v.b) := by
  rw [disjoint_left]
  rintro _ _ ⟨t, h, rfl⟩
  obtain ⟨u, hu, ht, inj⟩ := r.b_reg.cover.isLocalHomeomorph.isLocallyInjective t
  exact h ⟨u, hu.mem_nhds ht, inj⟩

lemma Voyage.codes (hx : ∀ i, p (x i) = (P i).center) {br : Berth ρ r}
    (V : Voyage P x a br.v) :
    Codes x a ρ r V.Q V.σ V.d := by
  intro j
  obtain ⟨t, ht, b, val⟩ := V.who j
  obtain ⟨γ, rfl⟩ := br.f.full _ _ (b.trans (hx _).symm)
  refine ⟨γ, ht, val.trans ?_⟩
  rw [← br.f.value γ (x (V.σ j))]
  rfl

lemma decode {K : Type} {Q : K → Port r.cap.X} {σ : K → I} {d : K → X}
    (br : Berth ρ r) (rel : Relay r.cap r.b P Q σ) (code : Codes x a ρ r Q σ d) :
    Send P x a br.v Q σ d := by
  refine ⟨away br P, rel, fun j => ?_⟩
  obtain ⟨γ, ht, val⟩ := code j
  refine ⟨_, ht, val.trans ?_⟩
  rw [← br.f.value γ (x (σ j))]
  rfl

/-! ## Descend all fillings -/

structure BoundaryEquivariance (ρ : deck p →* (X ≃ᵢ X)) (P : I → Port S)
    (x : I → U) (a : I → X) where
  f : U → X
  equivariant : Equivariant ρ f
  flat : FlatOnDisks p P f
  data (i) : f (x i) = a i
  match_fill {v : GeometricSystem ρ} (V : Voyage P x a v) {F : v.cap.X → X} :
    Filled V.Q V.d F → v.Carries f F

variable [Signal] [Space X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [Water.{u}]
  [IsSurface S] [ConnectedSpace S]

lemma ashore [Nonempty I] (hp : Reg p) (hr : Inlet c P R)
    (hx : ∀ i, p (x i) = (P i).center)
    {br : Berth ρ r} (ker : ρ.ker ≤ r.ψ.ker)
    (W : Voyage P x a br.v) :
    Nonempty (BoundaryEquivariance ρ P x a) := by
  let G := SurfaceEnergy.fill W.Q W.d
  have hg : Filled W.Q W.d G := (Water.supply W.h.relay.legal X).solve W.d
  let f z := G (r.cap.ι (r.q z))
  have all {v : GeometricSystem ρ} (V : Voyage P x a v) {F} (hf : Filled V.Q V.d F) :
      v.Carries f F := by
    have res := Water.supply V.h.relay.legal X
    refine ⟨?_, (res.lip hf).hold⟩
    intro t z e
    obtain ⟨D, m, g⟩ := br.factor hp v ker e
    have actual := pulled V W hr hx D hg
    rw [res.unique hf actual (V.h.relay.loaded v.finite _)]
    dsimp only
    rw [D.prolong.comm, m, g]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, all⟩⟩
  · intro γ z
    rw [← br.f.value γ z]
    exact (all W hg).eq (r.q (γ.val z)) z ((r.comm _).trans (deck_act γ z))
  · intro i z hz
    have low u (hu : p u ∈ (P i).disk) : f u ∈ range W.d := by
      obtain ⟨b, hb, -⟩ := CoverCompactification.prolong br.v.finite.hol br.v.finite.proper br.v.cap c
      refine W.low hg fun h => ?_
      have wet : c.ι (p u) ∈ ocean R := by
        have : p u = br.v.b (r.q u) := (r.comm _).symm
        rw [this, ← hb.comm (r.q u)]
        exact (W.seas hr hb).symm.subset h
      exact mem_ocean.mp (sea hr wet) i hu
    have loc : ∀ᶠ y in 𝓝[range W.d] (f z), y = f z := by
      rw [(finite_range _).isDiscrete.nhdsWithin _ (low z hz)]
      exact eventually_pure.mpr rfl
    have ct : Continuous f := hg.continuous.comp (r.cap.embed.continuous.comp r.q_hol.continuous)
    exact ((ct.tendsto z).eventually (eventually_nhdsWithin_iff.mp loc)).mono
      fun u h hu => h (low u hu)
  · intro i
    have t := W.value hg (t := r.q (x i)) ((r.comm _).trans (hx i))
    rw [br.value] at t
    exact t

variable [PureSpace X] [Charge.{u}] [FieldRecovery.SurfaceCosts.{u}]

omit [Signal] in
lemma rate (cl : TrivializationCostLaw ρ) (A : Nonempty I → Nonempty (BoundaryEquivariance ρ P x a))
    (V : Voyage P x a v) :
    fare ρ P x a = fee V.Q V.d / fiberDegree v.b := by
  suffices ∃ y : ℝ, ∀ (w : GeometricSystem ρ) {K : Type} [Finite K]
      (Q : K → Port w.cap.X) (σ : K → I) (d : K → X),
      Send P x a w Q σ d → y = fee Q d / fiberDegree w.b from
    Classical.epsilon_spec this v V.Q V.σ V.d V.h
  refine ⟨fee V.Q V.d / fiberDegree v.b, ?_⟩
  suffices ∀ (w : GeometricSystem ρ) (W : Voyage P x a w),
      fee V.Q V.d / fiberDegree v.b = fee W.Q W.d / fiberDegree w.b from
    fun w _ _ Q σ d h => this w ⟨_, Q, σ, d, h⟩
  intro w W
  cases isEmpty_or_nonempty I
  · have zero {v : GeometricSystem ρ} (V : Voyage P x a v) : fee V.Q V.d = 0 := by
      have := Function.isEmpty V.σ
      rw [Subsingleton.elim V.d (fun _ => Classical.ofNonempty)]
      exact (Charge.for_fee V.h.relay.legal X).const _
    rw [zero, zero, zero_div, zero_div]
  obtain ⟨ash⟩ := A ‹_›
  have repr {v : GeometricSystem ρ} (V : Voyage P x a v) :
      ∃ F, v.Carries ash.f F ∧ ENNReal.ofReal (fee V.Q V.d / fiberDegree v.b) = v.toll F := by
    have sol := (Water.supply V.h.relay.legal X).solve V.d
    refine ⟨_, ash.match_fill V sol, ?_⟩
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast v.finite.degree_pos),
      ENNReal.ofReal_natCast, GeometricSystem.toll, FieldRecovery.SurfaceCosts.temper.filled V.h.relay.legal sol]
  obtain ⟨_, hv, ev⟩ := repr V
  obtain ⟨_, hw, ew⟩ := repr W
  have nonneg {v : GeometricSystem ρ} (V : Voyage P x a v) :=
    div_nonneg ((Charge.for_fee V.h.relay.legal X).nonneg V.d)
      (Nat.cast_nonneg (fiberDegree v.b))
  rw [← ENNReal.ofReal_eq_ofReal_iff (nonneg V) (nonneg W), ev, ew]
  exact cl.independent ash.equivariant hv hw

lemma everything [Hoist] [Finite I] [IsSurface U]
    (hp : Reg p) (bh : Hol p)
    (hw : ∀ γ, WMap (ρ γ)) (hr : (range (ρ : deck p → X ≃ᵢ X)).Finite)
    (hr' : Inlet c P R)
    (cl : TrivializationCostLaw ρ) (hx : ∀ i, p (x i) = (P i).center) :
    ConfigurationCostLaw ρ P x a := by
  obtain ⟨s, ⟨berth⟩, ker⟩ := TrivializationEstimates.kernel hp bh ⟨c⟩ hw hr
  obtain ⟨W⟩ := depart x a hr' (away berth P)
  have floats : Nonempty I → Nonempty (BoundaryEquivariance ρ P x a) :=
    fun _ => ashore hp hr' hx ker W
  refine
    { good := ⟨_, away berth P⟩
      send := fun v h => by
        obtain ⟨V⟩ := depart x a hr' h
        exact ⟨_, V.fin, _, _, _, V.h⟩
      fare_eq := fun v _ _ Q σ d h =>
        rate cl floats (v := v) ⟨_, Q, σ, d, h⟩
      equivariant := fun [h : Nonempty I] => by
        obtain ⟨ash⟩ := floats h
        exact ⟨_, ash.equivariant, ash.flat, ash.data, fun _ _ _ Q σ d _ h hf =>
          (ash.match_fill ⟨_, Q, σ, d, h⟩ hf).eq⟩
      send_roof := fun r k => by
        obtain ⟨br⟩ := Berth.exists hp r k hw
        obtain ⟨V⟩ := depart x a hr' (away br P)
        exact ⟨_, V.fin, _, _, _, V.h.relay, V.codes hx⟩
      fare_roof := fun r _ _ Q σ d k rel code => by
        obtain ⟨br⟩ := Berth.exists hp r k hw
        rw [QuotientCharts.card_deck r.b_reg]
        exact rate cl floats (v := br.v) ⟨_, Q, σ, d, decode br rel code⟩
      fare_le := ?_ }
  intro f v F e flat data hf
  obtain ⟨G, hg⟩ := cl.transfer e hf berth.v
  have val z : G (s.cap.ι (s.q z)) = f z := by
    have m := hg.eq (s.q z) z (s.comm z)
    rw [berth.value] at m
    exact m
  rw [rate cl floats W, ENNReal.ofReal_div_of_pos
    (by exact_mod_cast berth.v.finite.degree_pos), ENNReal.ofReal_natCast, cl.independent e hf hg]
  refine ENNReal.div_le_div_right
    (FieldRecovery.SurfaceCosts.temper.fee_le W.h.relay.legal hg.hold W.d ?_) _
  intro j
  obtain ⟨γ, ht, d⟩ := W.codes hx j
  rw [d, ← data, ← e]
  exact relay_const s flat W.h.relay j (fun z _ => val z)
    (ht ▸ (W.Q j).center_mem_disk)

end Buoyant

theorem Ticket.of_prerequisites [Hoist] [Signal] [Cargo.{u}]
    [Water.{u}] [Charge.{u}] [FieldRecovery.SurfaceCosts.{u}] : Ticket.{u} where
  law _ hp bh c hw hr legal hx := by
    have := hp.connected
    have := hp.surj.connectedSpace hp.cover.continuous
    obtain ⟨_, inlet⟩ := Inlet.exists_inlet legal c.some
    exact Buoyant.everything hp bh hw hr inlet (Cargo.law hp bh c hw hr) hx

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter Function
open scoped Topology

universe u v

namespace CoverSamplingLaws

open scoped ENNReal
open FieldRecovery UL

/-! ## Sampling with degree normalization -/

variable {d : ℕ}

private def divide (h : 0 < d) : ℝ≥0∞ ≃o ℝ≥0∞ :=
  ENNReal.mulRightOrderIso (d:ℝ≥0∞)⁻¹
    (ENNReal.isUnit_iff.mpr ⟨by simp, by simp [h.ne']⟩)

lemma normalized {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    (e : NormalizedSampling S X) (hd : 0 < d) : CoverSamplingLaws.Sampling d S X := by
  let D := divide hd
  constructor
  · intro C α pos f hf A hA W hW
    exact e.limit pos hf A hA (D ⁻¹' W) (D.continuous.tendsto _ hW)
  · intro C f hf A hA J hJ
    let K h c := D.symm (J h c)
    obtain ⟨lo, hi⟩ := e.formula hf A hA K (by
      filter_upwards [hJ] with c hc
      filter_upwards [hc] with h ⟨ι, fin, P, g, eq⟩
      exact ⟨_, fin, _, g, (congrArg D.symm eq).trans (D.symm_apply_apply _)⟩)
    constructor
    · refine ((D.continuous.tendsto _).comp lo).congr (fun c => ?_)
      simp only [comp_apply, D.liminf_apply, K, D.apply_symm_apply]
    · refine ((D.continuous.tendsto _).comp hi).congr (fun c => ?_)
      simp only [comp_apply, D.limsup_apply, K, D.apply_symm_apply]
  · intro f hf r hr A B hA
    obtain ⟨δ, hd, b⟩ := e.lower hf (D.symm_apply_lt.mpr hr) A B hA
    exact ⟨δ, hd, fun h c g l ι fin P eng a a' =>
      D.symm_apply_lt.mp (b h c g l ι fin P eng a a')⟩

private lemma scale {K : Type*} (U : Ultrafilter K) (hd : 0 < d)
    {c : ℝ≥0∞} {f : K → ℝ≥0∞} (h : c ≤ (U.map f).lim) :
    c / d ≤ (U.map fun i => f i / d).lim := by
  have t (f : K → ℝ≥0∞) : Tendsto f U (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim
  let D := divide hd
  exact (D.monotone h).trans_eq (tendsto_nhds_unique
    ((D.continuous.tendsto _).comp (t f)) (t (D ∘ f)))

lemma claims [FieldRecovery.Cloud.{v,u}] (e : DerivativeSampling.{u}) (hd : 0 < d) : Claims.{u,v} d where
  lsc := (divide hd).continuous.comp_lowerSemicontinuous e.lsc (divide hd).monotone
  claims ht := normalized (e.claims ht) hd
  varying := fun U => fun o => fun h => fun hf hg l =>
    scale U hd (FieldRecovery.Cloud.lsc U o h hf hg l)
  scaled := fun U => fun r => fun o => fun h => fun hf hg l => by
    simpa only [div_eq_mul_inv, mul_assoc] using scale U hd (FieldRecovery.Cloud.scaled U r o h hf hg l)

/-! ## Deck symmetries -/

variable {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] {p : U → S}
  {X : Type u} [MetricSpace X] [WSpace X]
  {ρ : deck p →* (X ≃ᵢ X)} (w : GeometricSystem ρ)
  {c : Cap S} {z : w.cap.X → c.X}

-- Generalize Schanuel.Broadcast.LimitActions wMap_late_symm
lemma wmap_inv {e : X ≃ᵢ X} (h : WMap e) : WMap e.symm where
  continuous := e.symm.continuous
  map u v h' := by
    apply e.injective
    rw [IsometryEquiv.apply_symm_apply]
    exact (h.map v u (fun z => by rw [← h', IsometryEquiv.apply_symm_apply])).symm

lemma covers (hz : Prolong w.cap c w.b z) (δ : deck z) :
    ∃ m : w.T → w.T, Continuous m ∧ (∀ t, δ.val (w.cap.ι t) = w.cap.ι (m t)) ∧
      ∀ t, w.b (m t) = w.b t := by
  choose m eq using fun t => hz.clean (δ.val (w.cap.ι t)) ⟨_, by rw [deck_act δ, hz.comm]⟩
  refine ⟨m, w.cap.embed.isInducing.continuous_iff.mpr ?_, fun t => (eq t).symm, ?_⟩
  · exact (δ.val.continuous.comp w.cap.embed.continuous).congr fun t => (eq t).symm
  · intro t
    apply c.embed.injective
    rw [← hz.comm, eq, deck_act δ, hz.comm]

lemma exists_gauge (hp : Reg p) (hz : Prolong w.cap c w.b z) (δ : deck z) :
    ∃ g, Gauge w δ.val g := by
  obtain ⟨m, cm, eq, me⟩ := covers w hz δ
  obtain ⟨r,lc,ra⟩ := TrivializationEstimates.align hp w (fun t s => w.b t = s)
    w.frame w.const w.compat cm continuous_id (fun t => (me t).symm)
  obtain ⟨g, hg, eg, rg⟩ := EquivariantGeometry.extend w.cap lc
  refine ⟨g, hg, ?_, fun t => ⟨m t, eq t, me t, fun x h => ?_⟩⟩
  · intro u
    obtain ⟨t, ht⟩ := rg (mem_range_self u)
    obtain ⟨y,hy⟩ := hp.surj (w.b t)
    rw [← ht, ra t y ((me t).trans hy.symm)]
    exact (w.w _ _ ((me t).trans hy.symm)).comp (wmap_inv (w.w _ _ hy.symm))
  · rw [eg]
    exact eq_div_iff_mul_eq'.mp (ra _ _ ((me t).trans h))

variable [IsSurface S] [Boarding]
variable [Space X] [Nonempty X] [CompleteSpace X] [DiskSpace X] [Water.{u}]

lemma make (hp : Reg p) (hz : Prolong w.cap c w.b z) : Compass w z where
  extendsDeck γ := by
    obtain ⟨α, hol, act⟩ := CoverEndExtension.action w.cap (deck w.b) (Boarding.deck_hol w.finite)
    have eq : z ∘ (α γ) = z := by
      refine w.cap.dense.equalizer (hz.hol.continuous.comp (α γ).continuous)
        hz.hol.continuous (funext fun t => ?_)
      rw [comp_apply, comp_apply, comp_apply, act, hz.comm, hz.comm, deck_act γ]
    exact ⟨⟨α γ, congrFun eq⟩, act γ⟩
  gauge δ := by
    obtain ⟨g, G⟩ := exists_gauge w hp hz δ
    let : TopologicalSpace (X ≃ᵢ X) := ⊥
    have : DiscreteTopology (X ≃ᵢ X) := ⟨rfl⟩
    refine ⟨g, G, fun h H =>
      w.cap.dense.equalizer H.lc.continuous G.lc.continuous (funext fun t => ?_)⟩
    obtain ⟨s, e, -, rh⟩ := H.interior t
    obtain ⟨s', e', -, rg⟩ := G.interior t
    cases w.cap.embed.injective (e.symm.trans e')
    obtain ⟨x, hx⟩ := hp.surj (w.b t)
    exact mul_right_cancel ((rh x hx.symm).trans (rg x hx.symm).symm)
  field δ g G f F carries := by
    have ct := carries.hold.continuous
    have cont := TrivializationEstimates.continuous_twist G.lc ct
    refine congrFun (w.cap.dense.equalizer (ct.comp δ.val.continuous) cont (funext fun t => ?_))
    obtain ⟨s, e, b, rg⟩ := G.interior t
    obtain ⟨x, hx⟩ := hp.surj (w.b t)
    simp only [comp_apply]
    rw [e, carries.eq t x hx.symm, carries.eq s x (b.trans hx.symm), ← rg _ hx.symm]
    rfl
  solution δ g G ι _ P legal a σ disks data L fill y hy := by
    -- Related: symmetry of solutions sampled in FieldRecovery.Spray (`equivariant`).
    have W := Water.supply legal X
    have twisted := W.twist fill (G.lc.comp _) G.wmap
    have hδ := Boarding.deck_hol (hz.finiteHol w.finite) δ
    -- one-liner from StateSpace.Beta.Pay (`idok`)
    have wid : WMap (id : X → X) :=
      ⟨continuous_id, fun _ _ h => congrArg wCenter (ContinuousMap.ext h)⟩
    refine (W.natural legal twisted fill hδ ?_ wid (fun i =>
      ⟨σ i, mapsTo_iff_image_subset.mpr (disks i).subset, data i⟩) hy).symm
    intro u hu
    refine mem_ocean.mpr fun j hj => ?_
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact mem_ocean.mp hu i (δ.val.injective.mem_set_image.mp ((disks i).symm.subset hj))

end CoverSamplingLaws

theorem CoverSamplingLaws.of_prerequisites [Hoist] [Cargo.{u}] [Boarding] [Water.{u}] [FieldRecovery.Cloud.{v,u}]
    (p : FieldRecovery.DerivativeSampling.{u}) : CoverSamplingLaws.{u,v} where
  sampling hd := CoverSamplingLaws.claims p hd
  compass hp w := CoverSamplingLaws.make w hp
  behold := by
    intro S U _ _ _ _ _ _ b X _ _ _ _ _ _ _ ρ f hp bh c hw hr hf w F hF
    have := hp.connected
    have := hp.surj.connectedSpace hp.cover.continuous
    refine ⟨?_, TrivializationEstimates.overlooks c hF⟩
    have : Finite ρ.range := hr.to_subtype
    obtain ⟨r, k⟩ := Hoist.small_roof hp bh ⟨c⟩ ρ.ker inferInstance
    obtain ⟨_, h, val, -⟩ := (Cargo.law hp bh ⟨c⟩ hw hr).roof hf hF r k
    exact (funext val) ▸ (h.comp_hol r.cap.hol).comp_hol r.q_hol

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
