module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LowerBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompositionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination

/-!
# Balancing the determinant

A first primitive via the ultralimit, and invariance of the cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open TruncationCosts Expo
open scoped Alphabet

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
    {Ω : Expo p}

lemma Expo.Regular.same
    {X Y : Type 1} [MetricSpace X] [MetricSpace Y] [MeshCosts.Scale.{1,1}]
    {f : T → X} (hf : Ω.Regular f) {e : X → Y} (he : Isometry e)
    {B : Form X} {D : Form Y} (h : B.MapsTo D e) :
    Ω.J D (fun x => e (f x)) = Ω.J B f := by
  cases Ω with
  | shore g hp =>
    have lip : Lip f := by
      -- As in Admissible.lip.
      obtain ⟨d,s⟩ := hf
      exact (lip_iff_tension g hp.hol hp.reg.cover.isLocalHomeomorph).mpr
        (fun x => ⟨_,s x⟩)
    exact congrArg (fun μ : MeasureTheory.Measure S => (μ Set.univ).toReal) (MeshCosts.bill_post he h p lip)
  | stage =>
    obtain ⟨_,s⟩ := hf
    exact MeshCosts.meshJ_post he h _ _ s

variable [Digit] {A : Arena} [A.Spry]

/-- Switch between two finite monodromy problems. We will know both
fields already have the desired monodromies, so no need for global
intertwining of actions. (Also compare e.g. the embedding step in
PeriodBounds.HodgeBounds.ChangeSlot.) -/
lemma Arena.Hosts.switch [Pass] {X Y : Type} [Alphabet X] [Alphabet Y]
    {r s} {f : T → A X} {g : T → A Y} (hf : A.Hosts Ω r f)
    (hg : A.Hosts Ω s g) {e : A X → A Y}
    (he : Isometry e) (hw : WMap e) (h : ∀ x, g x = e (f x)) :
    A.total Ω g = A.total Ω f := by
  rw [hf.cash, hg.cash]
  obtain rfl : g = e ∘ f := funext h
  exact (FinitePricing.schedule Ω _).embedding hw he hf.tame hg.tame

lemma Arena.Hosts.change [Pass] {X Y : Type} [Alphabet X] [Alphabet Y]
    {r s} {f : T → A X} {g : T → A Y} (hf : A.Hosts Ω r f)
    (hg : A.Hosts Ω s g) (e : X ≃ Y) (h : ∀ x, g x = run e (f x)) :
    A.total Ω g = A.total Ω f :=
  hf.switch hg (isometry_run e) (PreservesInterpolation.wMap_run (X := A) (A := X) (B := Y) e) h

namespace StateSpace

section
variable [Pass] [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
    {ρ : deck p → Matrix ι ι ℤ} {τ : deck p → Matrix κ κ ℤ}
    {f : T → StateSpace A t ι} {g : T → StateSpace A t κ} {J K : ℝ}

lemma Quote.tensorWith (hJ : Quote Ω f J) (hK : Quote Ω g K)
    (hf : Hosts Ω ρ f) (hg : Hosts Ω τ g) :
    Quote Ω (fun x => (f x).tensor (g x)) (J + K) := by
  refine (hJ.add hK).congr (fun n => ?_)
  obtain ⟨⟨_,h,_⟩,c⟩ := (CircuitInequalities.menu A Ω).tensor
    (hf.board (.radius n)) (hg.board (.radius n))
  exact c.symm.trans (h.change ((hf.tensorWith hg).board (.radius n))
    (radial n : DigitBand (ι ⊕ κ)).divide.symm.toEquiv
    (fun x => restrict_tensor ..)).symm

lemma quote_const (Ω : Expo p) (x : StateSpace A t ι) :
    Quote Ω (fun _ => x) 0 := by
  classical
  cases nonempty_fintype ι
  refine tendsto_const_nhds.congr (fun n => ?_)
  exact (((hosts_const Ω x).board (.radius n)).cash.trans
    ((FinitePricing.schedule Ω _).const _)).symm

lemma quote_redirect (hf : Hosts Ω ρ f) (e : ι ≃ κ) :
    Quote Ω (fun x => (f x).reindex e) J ↔ Quote Ω f J := by
  unfold Quote
  apply of_eq
  congr 1
  exact funext fun n => (hf.board (.radius n)).change ((hf.redirect e).board (.radius n))
    ((radial n).relabel e).toEquiv (fun x => restrict_reindex ..)

end

end StateSpace

namespace TruncationCosts

class Full : Prop where
  pass : Pass
  rise : SweepEstimates.{0,1}
  spring : Spring.{1,1}
  scale : MeshCosts.Scale.{1,1}
  aurora : MeshCosts.UltralimitPullback.{1,0,1}
  polish : MeshCosts.Polish.{1,0}

attribute [scoped instance] Full.pass Full.rise Full.spring Full.scale Full.aurora Full.polish

variable [Full] {t : Therm} {ι : Type} [Finite ι]

lemma pureBackdrop : PureSpace (AmbientSpace A t ι) :=
  (SweepEstimates.up ..).pure (agrees_free _ _)

lemma purePad : PureSpace (StateSpace A t ι) :=
  letI := pureBackdrop (A := A) (t := t) (ι := ι)
  Spring.pure StateSpace.wMap_val one_pos (fun _ _ => (one_mul _).symm)

attribute [scoped instance] purePad pureBackdrop

end TruncationCosts

namespace StateSpace
variable [Full] [A.FlagInterpolation] [A.Fold] {t : Therm}

/-- A first primitive, invariant under the group |det| = 1. -/
structure Preliminary {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Form (StateSpace A t ι)) : Prop where
  valid : B.Valid
  maps (g : Matrix ι ι ℝ) (hg : |g.det| = 1) : B.MapsTo B (act g)
  realizes {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
    (Ω : Expo p) {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) : Quote Ω f (Ω.J B f)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Same immediate equivariance as Ticket.equivariant; here still
-- proving StateCosts.
omit [A.Spry] [DecidableEq ι] in
lemma Hosts.flat {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Equivariant (monodromy A t ρ) f := fun γ x => by rw [monodromy_coe hf.mono, hf.eqv]

lemma preliminary : ∃ B : Form (StateSpace A t ι), Preliminary B := by
  obtain ⟨B,h⟩ := MeshCosts.UltralimitPullback.mirror
    (fun n => (ArenaPricing.tariff A (box ι n)).valid)
    (h := rho) (fun n => lipschitz_restrict _)
    (fun x : StateSpace A t ι => x.val.raw) isometry_val wMap_val
    (fun x => AmbientSpace.lim_rho (lives x))
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have symm (g : Matrix ι ι ℝ) (hg : |g.det| = 1) : B.MapsTo B (act g) := by
    apply h.actions _ (fun n => run (code g n)) (fun _ => isometry_run _)
      (fun n => (ArenaPricing.tariff A (box ι n)).symmetry _)
    intro x
    apply Tendsto.mono_left _ hU
    have d := (implement hg (batch_code hg) x).dist (tendsto_rho (x.act g))
    rw [dist_self] at d
    exact d.congr (fun _ => (AmbientSpace.isometry_embed _).dist_eq ..)
  refine ⟨B,h.valid,symm,?_⟩
  intro T S _ _ p Ω ρ f hf
  refine Quote.of_limit hU ?_ hf
  cases Ω with
  | shore g hp =>
    have m γ : B.MapsTo B (monodromy A t ρ γ) := by
      rw [monodromy_coe hf.mono]
      exact symm _ (hf.mono.abs_det_cast γ)
    exact h.coast hp m ⟨hf.flat,hf.span⟩
      (fun n => A.monodromy (hf.mono.labels (.radius n)))
      (fun n => (ArenaPricing.tariff A (box ι n)).monodromy _)
      (fun n => (hf.board (.radius n)).tame.eqv)
  | stage _ M g q ℓ _ hg =>
    obtain ⟨_,s⟩ := hf.span
    exact h.mesh M hg s

variable {ρ : deck p → Matrix ι ι ℤ} {f : T → StateSpace A t ι}

lemma Preliminary.balance {B : Form (StateSpace A t ι)} (h : Preliminary B)
    (hf : Hosts Ω ρ f) (g : Matrix ι ι ℝ) (hg : g.det ≠ 0)
    (hw : Hosts Ω ρ (fun x => (f x).act g)) :
    Ω.J B (fun x => (f x).act g) = Ω.J B f := by
  obtain ⟨D,d⟩ := preliminary (A := A) (t := t) (ι := ι ⊕ ι)
  have eqn (k : T → StateSpace A t ι) (hk : Hosts Ω ρ k) (y : StateSpace A t ι) :
      Ω.J D (fun x => (k x).tensor y) = Ω.J B k := by
    have q := (h.realizes Ω hk).tensorWith (quote_const Ω y) hk (hosts_const _ y)
    rw [add_zero] at q
    exact tendsto_nhds_unique (d.realizes Ω (hk.tensorWith (hosts_const _ y))) q
  let y : StateSpace A t ι := Classical.ofNonempty
  rw [← eqn _ hw (y.act g⁻¹), ← eqn _ hf y]
  have hgi : (g⁻¹).det ≠ 0 := by simp [Matrix.det_nonsing_inv,hg]
  simp_rw [← act_tensor hg hgi]
  have hu : |(Matrix.fromBlocks g 0 0 g⁻¹).det| = 1 := by
    -- As in PeriodBounds.StateSpace.Step.MotionBalance (not importing).
    simp [Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv, hg]
  exact Regular.same (hf.tensorWith (hosts_const _ y)).span
    (isometry_act (abs_pos.mp (hu.symm ▸ one_pos))) (d.maps _ hu)

abbrev scl (ι : Type) [Fintype ι] [DecidableEq ι] : ℝˣ →* GL ι ℝ :=
  Units.map (algebraMap ℝ (Matrix ι ι ℝ)).toMonoidHom

/-- Average over positive scalars. -/
abbrev pollenAction : Units.posSubgroup ℝ →* (StateSpace A t ι ≃ᵢ StateSpace A t ι) :=
  ((realAction A t ι).comp (scl ι)).comp (Units.posSubgroup ℝ).subtype

omit [A.Spry] in
lemma pollen_w (s : Units.posSubgroup ℝ) :
    WMap (pollenAction (A := A) (t := t) (ι := ι) s) :=
  wMap_act (scl ι s).det_ne_zero

lemma Preliminary.isTariff {B D : Form (StateSpace A t ι)} (h : Preliminary B)
    (d : MeshCosts.Diamond pollenAction B D) :
    IsTariff D := by
  let a := pollenAction (A := A) (t := t) (ι := ι)
  have comm (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) (s : Units.posSubgroup ℝ) (x : StateSpace A t ι) :
      a s (x.act g) = (a s x).act g := by
    change (x.act g).act (scl ι s) = _
    rw [← act_mul (scl ι s).det_ne_zero hg]
    have e : (scl ι s).val * g = g * (scl ι s).val := Algebra.commutes s.val.val g
    rw [e, act_mul hg (scl ι s).det_ne_zero]
    rfl
  have symm (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) : D.MapsTo D (act g) := by
    let c := |g.det| ^ (Fintype.card ι : ℝ)⁻¹
    have cp : 0 < c := Real.rpow_pos_of_pos (abs_pos.mpr hg) _
    let s : Units.posSubgroup ℝ := ⟨Units.mk0 c cp.ne',cp⟩
    let k := c⁻¹ • g
    have unit : |k.det| = 1 := by
      cases isEmpty_or_nonempty ι
      · rw [Matrix.det_isEmpty, abs_one]
      rw [Matrix.det_smul, inv_pow, Real.rpow_inv_natCast_pow (abs_nonneg _) Fintype.card_ne_zero,
        abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hg)]
    have kn : k.det ≠ 0 := abs_pos.mp (unit.symm ▸ one_pos)
    have e : act g = (a s) ∘ act k := by
      have f : (scl ι s).val * k = g := by
        change (algebraMap _ _) c * k = g
        rw [← Algebra.smul_def, smul_inv_smul₀ cp.ne']
      exact funext fun x => (congrArg (fun m => x.act m) f.symm).trans
        (act_mul (scl ι s).det_ne_zero kn x)
    rw [e]
    exact MeshCosts.compose (isometry_act kn).lipschitzWith
      (d.keep _ (isometry_act kn) (comm k kn) (h.maps k unit)) (d.symm s)
  refine ⟨d.valid,?_,?_⟩
  · intro _ _ g hg
    apply symm
    convert! hg
  intro T S _ _ p Ω ρ f hf
  have hs (s : Units.posSubgroup ℝ) : Ω.J B (a s ∘ f) = Ω.J B f :=
    h.balance hf _ (scl ι s).det_ne_zero
      (hf.intertwining _ (scl ι s).det_ne_zero (fun _ => (Algebra.commutes s.val.val _).symm))
  have e : Ω.J D f = Ω.J B f := by
    cases Ω with
    | stage _ M g q ℓ _ hg =>
      obtain ⟨_,s⟩ := hf.span
      exact d.mesh M hg s hs
    | shore g hp =>
      exact d.coast hp
        (fun γ s x => by rw [monodromy_coe hf.mono]; exact comm _ (hf.mono.det_cast_ne γ) _ _)
        (fun γ => by rw [monodromy_coe hf.mono]; exact h.maps _ (hf.mono.abs_det_cast γ))
        ⟨hf.flat,hf.span⟩ hs
  rw [e]
  exact h.realizes Ω hf

lemma tariff_exists : ∃ B : Form (StateSpace A t ι), IsTariff B := by
  obtain ⟨B,h⟩ := preliminary (A := A) (t := t) (ι := ι)
  obtain ⟨D,d⟩ := MeshCosts.Polish.diamond h.valid pollenAction pollen_w
  exact ⟨D,h.isTariff d⟩

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
