module

public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.Uhlenbeck.CovariantJets
public import OAI.Yamabe.Uhlenbeck.LpDefs
import OAI.Yamabe.Uhlenbeck.Bootstrap
import OAI.Yamabe.Uhlenbeck.BlockDirac
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Monopole.ConfigurationSpin
import OAI.Yamabe.Manifolds.Bundle.SpinConnection
import OAI.Yamabe.Monopole.SpinGaugeLie
import OAI.Yamabe.Monopole.ChiralAction
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Uhlenbeck.LpBasic
import OAI.Yamabe.Uhlenbeck.GaugeCalculus
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Riemannian.Slice
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Solder.Basic
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Manifolds.Space.Local
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.BundleParametricSections
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open scoped Yamabe.NormedInstances

namespace Yamabe.Uhlenbeck.Estimates.DiracClosure
open Monopole Manifolds RadialGauge Filter Set Metric MeasureTheory

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

public section

/-- Claim of the jet bound with threshold `ε`, for smooth solutions of smoothly
varying augmented equations on a ball or punctured ball. -/
@[expose] def InteriorJetEstimate (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (ε : ℝ) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {punc : Bool} {r C : ℝ}
    {L : AugmentedEquation (FilterLimit l × E4) V} {T : Set (FilterLimit l)}
    {P : ι → Bundle E4 GaugeGroup} {z : ι → Configuration E4} {y : ι → E4 → V},
    (∀ k v, ‖ρ k v‖ = ‖v‖) →
    IsOpen T → .limitPoint ∈ T →
    L.RegularBackgroundOn 1 ρ (T ×ˢ ball 0 r) →
    (∀ᶠ i in l, ∀ x ∈ region punc r, ∀ j,
      ‖(L.slice (FilterLimit.at i)).solderForm.frame x j - E4.basis j‖ ≤ ε) →
    (∀ᶠ i in l, (P i).RegularOn ⊤ (region punc r)) →
    (∀ᶠ i in l,
      (L.slice (FilterLimit.at i)).Solves ((P i).push SpinGaugeGroup.gauge) ρ (z i) (y i) (region punc r)) →
    (∀ᶠ i in l, ∀ x ∈ region punc r, ‖(z i).v x‖ ≤ C ∧ ‖y i x‖ ≤ C) →
    (∀ᶠ i in l, ∀ j k, LpBound (volume.restrict (region punc r)) 2
      (curvatureComponents (P i) (z i).A j k) ε) →
    ∀ {s : ℝ}, 0 < s → s < r →
      CurvatureBounds l P (fun i => (z i).A) (region punc s) ∧
      BoundedCovariantJets l P (fun i => (z i).A) (SpinGaugeGroup.pos.comp SpinGaugeGroup.gauge)
        (fun i => (z i).v) (region punc s) ∧
      BoundedCovariantJets l P (fun i => (z i).A) (ρ.comp SpinGaugeGroup.gauge) y (region punc s)

end

/-!
## Background of the ball estimate

We package a family of augmented equations and solutions, without bounds.
-/

variable {ι : Type}

section Reps

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Restrict a combined representation to the gauge group. -/
abbrev restr (ρ : Rho SpinGaugeGroup W) : Rho GaugeGroup W := ρ.comp SpinGaugeGroup.gauge

/-- Gauge representation on the low-weight block of unknowns. -/
abbrev lowRep (ρ : Rho SpinGaugeGroup V) :=
  Pair.rep (restr SpinGaugeGroup.pos) (restr ρ)

end Reps

structure Family (ι V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  ρ : Rho SpinGaugeGroup V
  l : Filter ι
  T : Set (FilterLimit l)
  punctured : Bool
  r : ℝ
  L : AugmentedEquation (FilterLimit l × E4) V
  P : ι → Bundle E4 GaugeGroup
  z : ι → Configuration E4
  y : ι → E4 → V

namespace Family

abbrev gauIP : HasInnerProduct (Lie GaugeGroup) := HasInnerProduct.ofIPS GaugeAlgebra

attribute [local instance] gauIP

variable (d : Family ι V)

abbrev base := d.T ×ˢ ball (0 : E4) d.r
abbrev dom := region d.punctured d.r
abbrev slice (i : ι) := d.L.slice (FilterLimit.at i)
abbrev B (i : ι) := (d.P i).push SpinGaugeGroup.gauge
abbrev v (i : ι) := (d.z i).v
abbrev A (i : ι) : Connection E4 GaugeGroup := (d.z i).A
abbrev joined (i : ι) := (d.slice i).conn (d.A i)

structure Valid : Prop where
  open_T : IsOpen d.T
  mem_T : .limitPoint ∈ d.T
  equation : d.L.RegularBackgroundOn 1 d.ρ d.base
  bundle : ∀ᶠ i in d.l, (d.P i).RegularOn ⊤ d.dom
  solves : ∀ᶠ i in d.l, (d.slice i).Solves (d.B i) d.ρ (d.z i) (d.y i) d.dom

/-- The associated setting for the abstract covariant closure. -/
@[implicit_reducible] def s : DiracFamily ι GaugeGroup (Pair Spinor V) where
  l := d.l
  punctured := d.punctured
  r := d.r
  e j p := d.L.solderForm.frame p j
  co j k p := d.L.solderForm p (E4.basis j) k
  P := d.P
  A := d.A
  ρ := lowRep d.ρ
  q i x := Pair.mk (d.v i x) (d.y i x)

abbrev bg := d.s.bg

theorem poly_v : d.bg.PolynomialOrder (restr SpinGaugeGroup.pos) 0 d.v :=
  d.bg.poly_q.lin (restr SpinGaugeGroup.pos) (Pair.fstL Spinor V) (Pair.fst_inter _ _)

theorem poly_y : d.bg.PolynomialOrder (restr d.ρ) 0 d.y :=
  d.bg.poly_q.lin (restr d.ρ) (Pair.sndL Spinor V) (Pair.snd_inter _ _)

variable {d}
namespace Valid

theorem open_base (h : d.Valid) : IsOpen d.base := h.open_T.prod isOpen_ball

theorem lim (h : d.Valid) {x : E4} (hx : ‖x‖ < d.r) : (.limitPoint, x) ∈ d.base :=
  ⟨h.mem_T, mem_ball_zero_iff.mpr hx⟩

theorem ev (h : d.Valid) : ∀ᶠ i in d.l, ∀ x ∈ d.dom, (.at i, x) ∈ d.base := by
  filter_upwards [FilterLimit.tendsto_at.eventually (h.open_T.eventually_mem h.mem_T)] with i hi
  exact fun x hx => ⟨hi, mem_ball_zero_iff.mpr hx.1⟩

/-- Smoothness on the cloud gives base coefficients in the bootstrap algebra. -/
theorem to_base (h : d.Valid)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : FilterLimit d.l × E4 → W} (hf : ∀ p ∈ d.base, SmoothAt ⊤ f p) :
    d.bg.SmoothCoefficient f :=
  ⟨fun _ hx => hf _ (h.lim hx), h.ev.mono fun _ hi _ hx => hf _ (hi _ hx)⟩

end Valid

/-!
## Algebraicity of the equation terms

The Dirac, self-dual curvature and Laplace outputs have weight zero
in the block bootstrap algebra. This uses the equations.
-/

namespace Valid

variable {U W : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Evaluating any prescription (in the sense of `Monopole.Prescription`) on q gives a
weight-zero term. More generally we allow a fixed equivariant linear map
before applying the prescription, such as projection onto v. -/
theorem rx_poly (h : d.Valid) {τ : Rho SpinGaugeGroup U} {σ : Rho SpinGaugeGroup W}
    {f : FilterLimit d.l × E4 → U → W} (hf : Prescription.SmoothEquivariantOn 1 τ σ f d.base)
    (L : Pair Spinor V →L[ℝ] U) (hL : Intertwines (lowRep d.ρ) (restr τ) L) :
    d.bg.PolynomialOrder (restr σ) 0 (fun i x => f (.at i, x) (L (d.s.q i x))) := by
  have hso := hf.smooth
  rw [Bundle.push_one, Bundle.push_one, Bundle.push_one, Bundle.smoothFiberMapOn_one_iff] at hso
  let F (p : FilterLimit d.l × E4 × Pair Spinor V) := f (p.1, p.2.1) (L p.2.2)
  have smooth : ∀ t x, (t, x) ∈ d.base → ∀ a, SmoothAt ⊤ F (t, x, a) := by
    intro t x hx a
    have hsa : SmoothAt ⊤ (Function.uncurry f) ((t, x), L a) :=
      hso.smoothAt ((h.open_base.preimage continuous_fst).mem_nhds hx)
    have hc : SmoothAt ⊤ (fun p : FilterLimit d.l × E4 × Pair Spinor V => ((p.1, p.2.1), L p.2.2)) (t, x, a) :=
      (smoothAt_id.fst.prodMk smoothAt_id.snd.fst).prodMk (smoothAt_const.clm_apply smoothAt_id.snd.snd)
    exact hsa.comp_of_eq hc rfl
  refine .coeff (b := d.bg) (F := F) ?_
  constructor
  · exact fun _ hx => smooth _ _ (h.lim hx)
  · filter_upwards [h.ev] with i hi
    intro x hx a
    refine ⟨smooth _ _ (hi x hx) a, fun g => ?_⟩
    change f _ (L (lowRep d.ρ g a)) = _
    rw [hL]
    exact hf.eqv _ (hi x hx) _ _

/-- Both residuals together with the auxiliary Laplacian have weight zero. -/
theorem poly_pair (h : d.Valid) :
    d.bg.PolynomialOrder (restr (AugmentedEquation.target d.ρ)) 0 (fun i x =>
      ((d.slice i).operator (d.B i) (d.z i) x,
        ((d.B i).push d.ρ).laplacian (d.slice i).metric (Connection.push d.ρ (d.joined i)) (d.y i) x)) := by
  refine (h.rx_poly h.equation.add (Pair.cle Spinor V).toContinuousLinearMap
    (fun _ _ => rfl)).congr ?_
  filter_upwards [h.solves] with i hi
  intro x hx
  exact (sub_eq_zero.mp (hi.zero x hx)).symm

theorem poly_op (h : d.Valid) :
    d.bg.PolynomialOrder (restr SpinGaugeGroup.out) 0 (fun i => (d.slice i).operator (d.B i) (d.z i)) :=
  h.poly_pair.lin _ (ContinuousLinearMap.fst ℝ _ _) fun _ _ => rfl

theorem poly_dirac (h : d.Valid) :
    d.bg.PolynomialOrder (restr SpinGaugeGroup.neg) 0 (fun i => (d.slice i).dirac (d.B i) (d.A i) (d.v i)) :=
  h.poly_op.lin _ (ContinuousLinearMap.snd ℝ _ _) fun _ _ => rfl

theorem poly_Fplus (h : d.Valid) :
    d.bg.PolynomialOrder (restr SpinGaugeGroup.selfDual) 0 (fun i => (d.slice i).Fplus (d.B i) (d.A i)) := by
  have hp := h.poly_op.lin (restr SpinGaugeGroup.selfDual) (ContinuousLinearMap.fst ℝ _ _) fun _ _ => rfl
  have hr := h.rx_poly h.equation.equation.prescription (Pair.fstL Spinor V) (Pair.fst_inter _ _)
  exact (hp.add hr).congr (.of_forall fun _ _ _ => sub_add_cancel _ _)

theorem poly_lap (h : d.Valid) :
    d.bg.PolynomialOrder (restr d.ρ) 0 (fun i =>
      ((d.B i).push d.ρ).laplacian (d.slice i).metric (Connection.push d.ρ (d.joined i)) (d.y i)) :=
  h.poly_pair.lin _ (ContinuousLinearMap.snd ℝ _ _) fun _ _ => rfl

end Valid

/-!
## Regularity of the setting

The solder frame and spin connection coefficient are smooth on the cloud.
-/

theorem tb_cloud (l : Filter ι) : tangentBundle (FilterLimit l × E4) = 1 := by
  rw [tangentBundle_param, tangentBundle_self]
  rfl

namespace Valid

variable {p : FilterLimit d.l × E4}

theorem solder (h : d.Valid) (hp : p ∈ d.base) :
    d.L.solderForm.RegularAt 1 ⊤ p := by
  have hs := (h.equation.equation.solder p hp).regularAt (h.open_base.mem_nhds hp)
  rwa [Bundle.push_one] at hs

theorem sa_theta (h : d.Valid) (hp : p ∈ d.base) : SmoothAt ⊤ d.L.solderForm p := by
  have hs := (h.solder hp).smoothSectionWithin
  rwa [tb_cloud, Bundle.hom_one_one, Bundle.smoothSectionWithin_one] at hs

theorem sa_inv (h : d.Valid) (hp : p ∈ d.base) :
    SmoothAt ⊤ (fun z => (d.L.solderForm z).inverse) p := by
  have hs := (h.solder hp).smoothSectionWithin_inverse
  rwa [tb_cloud, Bundle.hom_one_one, Bundle.smoothSectionWithin_one] at hs

theorem sa_spin (h : d.Valid) (hp : p ∈ d.base) : SmoothAt ⊤ d.L.rotationConnection p := by
  have hs := Bundle.smoothConnectionWithin_one_iff.mp (h.equation.equation.alpha p hp)
  rw [tb_cloud, Bundle.hom_one_one, Bundle.smoothSectionWithin_one] at hs
  exact hs.smoothAt (h.open_base.mem_nhds hp)

theorem smooth_frame (h : d.Valid) (j : Fin 4) : d.bg.SmoothCoefficient (d.s.e j) :=
  h.to_base fun _ hp => (h.sa_inv hp).clm_apply smoothAt_const

theorem smooth_coframe (h : d.Valid) (j k : Fin 4) : d.bg.SmoothCoefficient (d.s.co j k) :=
  h.to_base fun _ hp =>
    smoothAt_const (y := E4.proj k) |>.clm_apply ((h.sa_theta hp).clm_apply smoothAt_const)

theorem fields (h : d.Valid) : ∀ᶠ i in d.l,
    RegularConnection (d.P i) (d.A i) d.dom ∧
    SmoothSection (d.P i) d.s.ρ (d.s.q i) d.dom := by
  filter_upwards [h.bundle, h.solves] with i hi hz
  have ha := hz.conf.A
  rw [B, Bundle.adjointGaugeBundle_push_gauge] at ha
  refine ⟨⟨isOpen_region _ _, hi, ?_⟩, Pair.sec hz.conf.v hz.aux⟩
  exact fun x hx => (Bundle.smoothConnectionWithin_gauAdjProj hx (uniqueDiffOnLeaves_of_isOpen (isOpen_region ..))
    ((hi x hx).of_le le_top)).mp (ha x hx)

theorem good (h : d.Valid) : d.s.Regular where
  fields := h.fields
  frame := h.smooth_frame
  coframe := h.smooth_coframe
  expansion := h.ev.mono fun _ hi x hx j =>
    (d.L.solderForm.frame_repr (h.solder (hi x hx)).isInvertible (E4.basis j)).symm

end Valid

/-!
## Splitting the combined covariant derivative

On the ball, the spin connection adds a weight-zero correction to each
gauge covariant derivative in the solder frame. This works for any
representation of the combined group.
-/

section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (d) (τ : Rho SpinGaugeGroup W)

def spinAct : Lie SO4 →L[ℝ] W →L[ℝ] W :=
  (τ.comp SpinGaugeGroup.spin).dLie

theorem joined_push (i : ι) :
    Connection.push τ (d.joined i) =
      Connection.push (restr τ) (d.A i) +
      fun x => (spinAct τ).comp ((d.slice i).rotationConnection x) := by
  funext x
  apply ContinuousLinearMap.ext
  intro X
  change τ.dLie ((d.slice i).rotationConnection x X, d.A i x X) =
    (τ.comp SpinGaugeGroup.gauge).dLie (d.A i x X) +
    (τ.comp SpinGaugeGroup.spin).dLie ((d.slice i).rotationConnection x X)
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_add,
    SpinGaugeGroup.dLie_gauge, SpinGaugeGroup.dLie_spin]
  apply congrArg τ.dLie
  apply Prod.ext
  · exact (zero_add _).symm
  · exact (add_zero _).symm

theorem spin_inter (g : GaugeGroup) (a : Lie SO4) (u : W) :
    spinAct τ a (restr τ g u) = restr τ g (spinAct τ a u) := by
  let σ := τ.comp SpinGaugeGroup.spin
  have e : Intertwines σ σ (restr τ g).toContinuousLinearMap := by
    intro s v
    change (τ (SpinGaugeGroup.gauge g) * τ (SpinGaugeGroup.spin s)) v = (τ (SpinGaugeGroup.spin s) * τ (SpinGaugeGroup.gauge g)) v
    rw [← map_mul, ← map_mul, SpinGaugeGroup.gauge_mul_spin, SpinGaugeGroup.spin_mul_gauge]
  exact SmoothGroupHom.dLie_link σ σ _ e a u

/-- Combined covariant derivative along a family of vector fields. -/
def nabla (X : ι → E4 → E4) (u : ι → E4 → W) (i : ι) (x : E4) : W :=
  ((d.B i).push τ).covariantDerivative (Connection.push τ (d.joined i)) (u i) x (X i x)

/-- Zeroth-order spin correction to a gauge covariant derivative. -/
def corr (X : ι → E4 → E4) (u : ι → E4 → W) (i : ι) (x : E4) : W :=
  spinAct τ ((d.slice i).rotationConnection x (X i x)) (u i x)

theorem nabla_eq (X : ι → E4 → E4) (u : ι → E4 → W) (i : ι) (x : E4) :
    d.nabla τ X u i x =
      covariantDeriv (d.P i) (d.A i) (restr τ) (X i x) (u i) x + d.corr τ X u i x := by
  rw [nabla, Bundle.covariantDerivative, joined_push, Bundle.covariantDerivativeWithin_add_conn]
  rfl

theorem nabla_frame (j : Fin 4) (u : ι → E4 → W) (i : ι) (x : E4) :
    d.nabla τ (d.s.X j) u i x =
      d.s.δ (restr τ) j u i x + d.corr τ (d.s.X j) u i x :=
  nabla_eq ..

namespace Valid
variable {d τ}

variable {X : ι → E4 → E4} {n : ℕ} {u : ι → E4 → W}

theorem corr_poly (h : d.Valid)
    (hX : d.bg.PolynomialOrder (SmoothGroupHom.trivialGL GaugeGroup E4) 0 X)
    (hu : d.bg.PolynomialOrder (restr τ) n u) :
    d.bg.PolynomialOrder (restr τ) n (d.corr τ X u) := by
  have ha := (h.to_base fun _ hp => h.sa_spin hp).field.bil hX (SmoothGroupHom.trivialGL GaugeGroup (Lie SO4))
    (ContinuousLinearMap.id ℝ _) (fun _ _ _ => rfl)
  exact (ha.bil hu (restr τ) (spinAct τ) (spin_inter τ)).mono (Nat.zero_add n).le

theorem frame_poly (h : d.Valid) (j : Fin 4) :
    d.bg.PolynomialOrder (SmoothGroupHom.trivialGL GaugeGroup E4) 0 (d.s.X j) :=
  (h.smooth_frame j).field

theorem nabla_poly (h : d.Valid)
    (hX : d.bg.PolynomialOrder (SmoothGroupHom.trivialGL GaugeGroup E4) 0 X)
    (hu : d.bg.PolynomialOrder (restr τ) n u) :
    d.bg.PolynomialOrder (restr τ) (n+1) (d.nabla τ X u) :=
  ((hu.covariantDeriv h.good.valid h.good.grad hX).add
    ((h.corr_poly hX hu).mono (Nat.le_succ n))).congr
      (.of_forall fun _ _ _ => (d.nabla_eq _ _ _ _ _).symm)

/-- The spin correction saves one power also in double derivatives. -/
theorem second_corr (h : d.Valid) (hu : d.bg.PolynomialOrder (restr τ) n u) (j : Fin 4) :
    d.bg.PolynomialOrder (restr τ) (n+1) (fun i x =>
      d.nabla τ (d.s.X j) (d.nabla τ (d.s.X j) u) i x -
      d.s.δ (restr τ) j (d.s.δ (restr τ) j u) i x) := by
  have hc := h.corr_poly (h.frame_poly j) hu
  have hn := h.nabla_poly (h.frame_poly j) hu
  have hd := h.good.delta hu j
  refine ((h.good.delta hc j).add (h.corr_poly (h.frame_poly j) hn)).congr ?_
  filter_upwards [h.good.eventually_smoothAtSlice, hc.sec h.good.valid, hd.sec h.good.valid] with i hi hci hdi
  intro x hx
  have hsplit :
      d.s.δ (restr τ) j (d.nabla τ (d.s.X j) u) i x =
        d.s.δ (restr τ) j (d.s.δ (restr τ) j u) i x +
        d.s.δ (restr τ) j (d.corr τ (d.s.X j) u) i x := by
    rw [show d.nabla τ (d.s.X j) u = _ from funext fun _ => funext fun _ => d.nabla_frame ..]
    exact covariantDeriv_add hi.regularConnection hdi hci hx _
  rw [d.nabla_frame _ _ (d.nabla τ _ _), hsplit]
  abel

end Valid

end

/-!
## Div-grad of the spinor

Use the Clifford relations to pass from the Dirac equation to the
weight-one div-grad condition.
-/

abbrev c (j : Fin 4) := Spinor.cliff (E4.basis j)
abbrev c' (j : Fin 4) := -Spinor.cliff' (E4.basis j)

theorem cliff_inter (j : Fin 4) :
    Intertwines (restr SpinGaugeGroup.pos) (restr SpinGaugeGroup.neg) (c j) := by
  intro g u
  change Spinor.cliff _ (SpinGaugeGroup.pos (SpinGaugeGroup.gauge g) u) = SpinGaugeGroup.neg (SpinGaugeGroup.gauge g) (Spinor.cliff _ _)
  simp only [SpinGaugeGroup.pos_gauge, SpinGaugeGroup.neg_gauge, Spinor.cliff_apply, Spinor.gauge_scalar]

theorem cliff'_inter (j : Fin 4) :
    Intertwines (restr SpinGaugeGroup.neg) (restr SpinGaugeGroup.pos) (c' j) := by
  intro g u
  change -Spinor.cliff' _ (SpinGaugeGroup.neg (SpinGaugeGroup.gauge g) u) = SpinGaugeGroup.pos (SpinGaugeGroup.gauge g) (-Spinor.cliff' _ _)
  simp only [SpinGaugeGroup.pos_gauge, SpinGaugeGroup.neg_gauge, Spinor.cliff'_apply, neg_neg, Spinor.gauge_scalar]

theorem diag (j : Fin 4) (u : Spinor) : c' j (c j u) = u := by
  simp [c', c]

theorem off (j k : Fin 4) (hne : j ≠ k) (u : Spinor) :
    c' j (c k u) = -c' k (c j u) := by
  rw [← add_eq_zero_iff_eq_neg]
  simp only [c', c, _root_.neg_apply, ← neg_add, Spinor.cliff'_cliff_add,
    E4.basis.orthonormal.2 hne, mul_zero, zero_smul, neg_zero]

theorem Valid.trace_v (h : d.Valid) (hs : d.s.SelfDualOrderZero) :
    d.bg.PolynomialOrder (restr SpinGaugeGroup.pos) 1 (d.s.lap₀ (restr SpinGaugeGroup.pos) d.v) := by
  refine h.good.trace_cliff hs c c' diag off cliff_inter cliff'_inter d.poly_v ?_
  have hd : d.bg.PolynomialOrder (restr SpinGaugeGroup.neg) 0
      (fun i x => ∑ j, c j (d.nabla SpinGaugeGroup.pos (d.s.X j) d.v i x)) := by
    refine h.poly_dirac.congr (.of_forall fun i x _ => ?_)
    exact Dirac.operatorWithin_apply E4.basis ..
  have hc := BootstrapData.PolynomialOrder.sum_all fun j =>
    (h.corr_poly (h.frame_poly j) d.poly_v).lin _ (c j) (cliff_inter j)
  refine (hd.sub hc).congr (.of_forall fun _ _ _ => ?_)
  simp only [d.nabla_frame, map_add, Finset.sum_add_distrib, add_sub_cancel_right]

/-!
## Weight of the gauge self-dual curvature

Project the curvature equation into frame components, relating
`AdjointGaugeGroup`-curvature with `GaugeGroup`-curvature.
-/

theorem sd_inter (i : Fin 3) :
    Intertwines (restr SpinGaugeGroup.selfDual) (Lie.Ad GaugeGroup) (DualityComponents.proj i) := by
  intro g ω
  exact SpinGaugeGroup.selfDual_gauge_apply g ω i

theorem select_component {j k m} (c : Cycle j k m) :
    ∃ i : Fin 3, ∀ ω : Alternating E4 GaugeAlgebra 2,
      DualityComponents.plus ω i = ω ![E4.basis 0, E4.basis j] + ω ![E4.basis k, E4.basis m] := by
  cases c
  · exact ⟨0, fun ω => by rw [DualityComponents.plus_apply]; rfl⟩
  · refine ⟨1, fun ω => ?_⟩
    rw [DualityComponents.plus_apply, alt_swap ω (E4.basis 3) (E4.basis 1), ← sub_eq_add_neg]
    rfl
  · exact ⟨2, fun ω => by rw [DualityComponents.plus_apply]; rfl⟩

theorem pull_pair (f : E4 →L[ℝ] E4) (ω : Alternating E4 GaugeAlgebra 2) (u v : E4) :
    Alternating.pull f ω ![u, v] = ω ![f u, f v] :=
  congrArg ω (show f ∘ ![u, v] = _ from funext fun i => by fin_cases i <;> rfl)

theorem Valid.sd (h : d.Valid) : d.s.SelfDualOrderZero := by
  intro j k m c
  obtain ⟨i, hi⟩ := select_component c
  refine (h.poly_Fplus.lin _ _ (sd_inter i)).congr ?_
  filter_upwards [h.fields] with t ht
  intro x hx
  have hc : (d.B t).adjointGaugeBundle.curvature (d.A t) x = (d.P t).curvature (d.A t) x := by
    rw [B, Bundle.adjointGaugeBundle_push_gauge]
    have hn := ht.1.op.mem_nhds hx
    rw [← Bundle.curvatureWithin_of_mem_nhds hn, ← Bundle.curvatureWithin_of_mem_nhds hn]
    exact Bundle.curvatureWithin_gauAdjProj hx (uniqueDiffOnLeaves_of_isOpen ht.1.op)
      ((ht.1.pb x hx).of_le le_top) ((ht.1.conn x hx).of_le le_top)
  change DualityComponents.plus (Alternating.pull ((d.slice t).solderForm x).inverse ((d.B t).adjointGaugeBundle.curvature (d.A t) x)) i = _
  rw [hc, hi, pull_pair, pull_pair]
  rfl

/-!
## Levi-Civita correction for tracing

The Levi-Civita acceleration of each solder frame vector is another
smooth base vector field, hence has weight zero.
-/

def accel (d : Family ι V) (j : Fin 4) (i : ι) (x : E4) : E4 :=
  (tangentBundle E4).covariantDerivative (d.slice i).metric.leviCivita (d.s.X j i) x (d.s.X j i x)

namespace Valid

theorem metric (h : d.Valid) {p} (hp : p ∈ d.base) : d.L.metric.SmoothMetricAt ⊤ p :=
  (h.solder hp).metric_one

theorem sa_leviCivita (h : d.Valid) {p} (hp : p ∈ d.base) : SmoothAt ⊤ d.L.metric.leviCivita p := by
  have hc := (h.metric hp).smoothConnectionWithin_leviCivitaWithin ⊤ (mem_univ _) uniqueDiffOnLeaves_univ
  rwa [tb_cloud, Bundle.smoothConnectionWithin_one_iff, tb_cloud, Bundle.hom_one_one, Bundle.smoothSectionWithin_one] at hc

theorem base_accel (h : d.Valid) (j : Fin 4) :
    d.bg.SmoothCoefficient (fun p =>
      fderiv ℝ (fun x => d.s.e j (p.1, x)) p.2 (d.s.e j p) +
      d.L.metric.leviCivita p (d.s.e j p) (d.s.e j p)) := by
  refine h.to_base fun p hp => ?_
  have he : SmoothAt ⊤ (d.s.e j) p := (h.sa_inv hp).clm_apply smoothAt_const
  exact ((he.fderiv_right le_top).clm_apply he).add
    (((h.sa_leviCivita hp).clm_apply he).clm_apply he)

theorem accel_poly (h : d.Valid) (j : Fin 4) :
    d.bg.PolynomialOrder (SmoothGroupHom.trivialGL GaugeGroup E4) 0 (d.accel j) := by
  refine (h.base_accel j).field.congr ?_
  apply Eventually.of_forall
  intro i x hx
  have hlc : (d.slice i).metric.leviCivita x = d.L.metric.leviCivita (.at i, x) :=
    (Riemannian.leviCivita_slice d.L.metric (.at i) x).symm
  rw [accel, tangentBundle_self, Bundle.covariantDerivative, Bundle.one_covariantDerivativeWithin, hlc,
    show diffWithin (d.s.X j i) univ x = _ from diff_selfModel _ _]
  rfl

end Valid

/-!
## Div-grad of the auxiliary field

Correct the combined Laplacian by the Levi-Civita frame acceleration
term, then remove spin corrections.
-/

namespace Valid

theorem gram_frame (h : d.Valid) {i : ι} {x : E4} (hp : (.at i, x) ∈ d.base) :
    IsGramFrame ((d.slice i).metric x) (fun j => d.s.X j i x) := by
  have hs := (h.solder hp).isInvertible
  refine ⟨(h.metric hp).isGram, fun v => ?_⟩
  change (∑ j, d.L.solderForm.metric _ (d.L.solderForm.frame (.at i, x) j) v • _) = v
  simp_rw [d.L.solderForm.metric_frame hs]
  exact d.L.solderForm.frame_repr hs v

theorem ca_spin (h : d.Valid) {i : ι} {x : E4} (hp : (.at i, x) ∈ d.base) :
    (d.B i).rotationBundle.SmoothConnectionAt ⊤ (d.slice i).rotationConnection x := by
  have hrot : (d.B i).rotationBundle = 1 := (d.P i).rotationBundle_push_gauge
  rw [hrot, Bundle.SmoothConnectionAt, Bundle.smoothConnectionWithin_one_iff, tangentBundle_self, Bundle.hom_one_one, Bundle.smoothSectionWithin_one]
  exact (h.sa_spin hp).comp (smoothAt_const.prodMk smoothAt_id)

theorem trace_joined (h : d.Valid) :
    d.bg.PolynomialOrder (restr d.ρ) 1 (fun i x =>
      ∑ j, d.nabla d.ρ (d.s.X j) (d.nabla d.ρ (d.s.X j) d.y) i x) := by
  have ha := BootstrapData.PolynomialOrder.sum_all fun j => h.nabla_poly (h.accel_poly j) d.poly_y
  refine ((h.poly_lap.mono (Nat.zero_le 1)).add ha).congr ?_
  filter_upwards [h.ev, h.solves] with i hg hz
  intro x hx
  have hn := (isOpen_region ..).mem_nhds hx
  have hb := (hz.b x hx).regularAt hn
  have hb1 := hb.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have hc : (d.B i).SmoothConnectionAt ⊤ (d.joined i) x :=
    (Bundle.smoothConnectionAt_joinConn_iff hb1).mpr
      ⟨h.ca_spin (hg x hx), (Bundle.smoothConnectionWithin_of_mem_nhds hn).mp (hz.conf.A x hx)⟩
  rw [← eq_sub_iff_add_eq]
  exact Bundle.laplacianWithin_expansion (e := fun x j => d.s.X j i x) uniqueDiffOnLeaves_univ (mem_univ _)
    ((hb.push d.ρ).of_le le_top)
    ((Bundle.SmoothConnectionWithin.push hc d.ρ (mem_univ x) uniqueDiffOnLeaves_univ hb1).of_le le_top)
    (((hz.aux x hx).smoothSectionAt hn).of_le le_top)
    (fun j => by
      rw [tangentBundle_self, Bundle.smoothSectionWithin_one]
      have he : SmoothAt ⊤ (d.s.e j) (.at i, x) := (h.sa_inv (hg x hx)).clm_apply smoothAt_const
      exact (he.comp (smoothAt_const.prodMk smoothAt_id)).of_le le_top)
    (h.gram_frame (hg x hx))

theorem trace_y (h : d.Valid) :
    d.bg.PolynomialOrder (restr d.ρ) 1 (d.s.lap₀ (restr d.ρ) d.y) := by
  have hc := BootstrapData.PolynomialOrder.sum_all fun j => h.second_corr d.poly_y j
  refine (h.trace_joined.sub hc).congr (.of_forall fun _ _ _ => ?_)
  rw [Finset.sum_sub_distrib, sub_sub_cancel]
  rfl

end Valid

/-!
## Interior jet estimate, conclusion

The hypotheses for the covariant closure are now established, yielding
a closed block Dirac system with the initialization needed for bootstrapping.
-/

theorem Valid.trace (h : d.Valid) : d.s.LaplacianPolynomialGrowth :=
  Pair.poly (b := d.bg) (τ := restr SpinGaugeGroup.pos) (σ := restr d.ρ)
    (h.good.trace_proj _ (Pair.fst_inter _ _) (h.trace_v h.sd))
    (h.good.trace_proj _ (Pair.snd_inter _ _) h.trace_y)

theorem Valid.bootstrap (h : d.Valid) (hb : d.s.Bounds) :
    d.bg.BootstrapHypotheses d.s.e FourComponents.symbol :=
  h.good.bootstrap hb h.sd h.trace

end Family

attribute [local instance] Family.gauIP

theorem exists_interiorJetEstimate (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)) :
    ∃ ε, 0 < ε ∧ InteriorJetEstimate ρ ε := by
  refine ⟨min BootstrapData.frameThresh (DiracFamily.curvSmall (lowRep ρ)),
    lt_min BootstrapData.frameThresh_pos (DiracFamily.curvSmall_pos _), ?_⟩
  intro ι l punc r C L T P z y ho hT hm hL he hP hz hC hsml s hs hsr
  let d : Family ι V := ⟨ρ, l, T, punc, r, L, P, z, y⟩
  have hd : d.Valid := ⟨hT, hm, hL, hP, hz⟩
  have hb : d.s.Bounds := by
    constructor
    · exact Pair.orth (fun _ _ => SpinGaugeGroup.norm_pos _ _) (fun _ _ => ho _ _)
    · exact GaugeGroup.norm_ad
    · intro t _ ht
      refine ⟨C+C, hC.mono fun i hi x hx => ?_⟩
      obtain ⟨hv, hy⟩ := hi x (region_mono ht.le hx)
      exact (Pair.norm_le _).trans (add_le_add hv hy)
    · exact he.mono fun i hi j x hx => (hi x hx j).trans (min_le_left ..)
    · exact hsml.mono fun i hi j k => (hi j k).trans (min_le_right ..)
  have boot := hd.bootstrap hb
  exact ⟨boot.boundedCurv s hs hsr, d.poly_v.boundedJet boot s hs hsr,
    d.poly_y.boundedJet boot s hs hsr⟩

/-! ## Main theorem -/

public section

variable (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V))

/-- Threshold for both curvature smallness and frame closeness. -/
def threshold : ℝ :=
  Classical.epsilon (fun ε : ℝ => 0 < ε ∧ InteriorJetEstimate ρ ε)

theorem threshold_pos : 0 < threshold ρ :=
  (Classical.epsilon_spec (exists_interiorJetEstimate ρ)).1

/-- Translate the augmented equations into a Dirac system and
deduce bounds on all covariant jets. See `InteriorJetEstimate`. -/
theorem close_jet : InteriorJetEstimate ρ (threshold ρ) :=
  (Classical.epsilon_spec (exists_interiorJetEstimate ρ)).2

end

end Yamabe.Uhlenbeck.Estimates.DiracClosure

end

end OAI
