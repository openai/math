module

public import OAI.Yamabe.Dirac.Matter
public import OAI.Yamabe.RoundSphere.CanonicalBundlesDef
public import OAI.Yamabe.Index.RoundSymbol
public import OAI.Yamabe.Dirac.CliffordIndexDef
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Dirac.Bochner
import OAI.Yamabe.AntiSelfDual.Round
import OAI.Yamabe.Dirac.LeviCivita
import OAI.Yamabe.Dirac.MatterCurvature
import OAI.Yamabe.RoundSphere.Curvature
import OAI.Yamabe.RoundSphere.SphereTopology
import OAI.Yamabe.Clutching.CanonicalBundle
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.ConnectionUniqueness
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.SolderConnection

namespace OAI

/-!
# Reference indices on the round sphere

Two anchor calculations at zero charge:

* Real scalar adjoint augmented anti-self-dual: kernel consists of constants, index 1.
* Spinor: zero kernel in either chirality, index 0.

We apply the Weitzenböck formulas to connections with trivial gauge part.
On the round sphere the curvature acts by 3 on one-forms, 4 on self-dual
forms, and 12/4 on spinors. Every kernel section is parallel with curvature
action zero, so only the scalar summand contributes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

/-! ## From Bochner conclusions to Dirac kernels

Suppose all smooth kernel sections are parallel and their values at a point
are forced onto the span of an invariant vector (possibly zero). Then the
kernel is exactly the span of the corresponding constant section.
-/

namespace Yamabe.Index.RoundAnchor
open Manifolds Dirac Elliptic

variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
variable {rot : K →G (E ≃L[ℝ] E)} (r : CliffordAction rot S T)
venues X F
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {θ : Solder X E} {B : Bundle X K} {A : Connection X K}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [CompactSpace
    X] in
private theorem smoothKer_eq
    (hB : B.Regular ⊤) (hA : B.SmoothConnection ⊤ A)
    (x : X) (w : S) (hw : ∀ k, r.ρ k w = w)
    (hb : ∀ u, (B.push r.ρ).SmoothSection ⊤ u → r.operator θ B A u = 0 →
      (B.push r.ρ).covariantDerivative (Connection.push r.ρ A) u = 0 ∧ ∃ c : ℝ, u x = c • w) :
    smoothKernel (B.push r.ρ) (r.operator θ B A) = ℝ ∙ (fun _ : X => w) := by
  have hsm : (B.push r.ρ).SmoothSection ⊤ (fun _ => w) :=
    fun _ => Bundle.smoothSectionWithin_const (fun _ => hw _)
  apply le_antisymm
  · rw [smoothKernel, Submodule.span_le]
    rintro u ⟨hu, hu0⟩
    obtain ⟨hd, c, hx⟩ := hb u hu hu0
    -- Compare with the corresponding invariant section via parallel uniqueness.
    have hc : ∀ k, r.ρ k (c • w) = c • w := fun k => by rw [map_smul, hw]
    have heq : u = fun _ => c • w :=
      ((hB.push r.ρ).of_le le_top).ext_covariantDerivative
        ((hA.push r.ρ (hB.of_le le_top)).of_le le_top)
        (hu.of_le le_top) ((hsm.const_smul c).of_le le_top)
        (hd.trans (B.covariantDerivativeWithin_invariant A r.ρ Set.univ _ hc).symm) hx
    exact Submodule.mem_span_singleton.mpr ⟨c, heq.symm⟩
  · rw [smoothKernel, Submodule.span_singleton_le_iff_mem]
    apply Submodule.subset_span
    refine ⟨hsm, ?_⟩
    funext y
    unfold CliffordAction.operator operator operatorWithin
    rw [B.covariantDerivativeWithin_invariant A r.ρ Set.univ w hw, Pi.zero_apply, map_zero]
    rfl

variable (hB : B.Regular ⊤) (hθ : Solder.Regular (B.push rot) ⊤ θ)
    (hA : B.SmoothConnection ⊤ A) (hlc : LeviCivitaCompatible rot θ B A)
include hB hθ hA hlc

theorem ker_of_curv
    (w : S) (hw : ∀ k, r.ρ k w = w)
    (hR : ∀ (x : X) (v : S),
      let q := r.g v (r.curvatureTerm (Alternating.pull (θ x).inverse (B.curvature A x)) v)
      0 ≤ q ∧ (q = 0 → ∃ c : ℝ, v = c • w)) :
    smoothKernel (B.push r.ρ) (r.operator θ B A) = ℝ ∙ (fun _ : X => w) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  apply smoothKer_eq r hB hA x w hw
  intro u hu hu0
  have ⟨hp, hz⟩ := r.bochner hB hθ hA hlc (hu.of_le le_top) hu0
    (fun y => (hR y (u y)).1)
  exact ⟨hp, (hR x (u x)).2 (hz x)⟩

theorem dim_zero
    (hR : ∀ (x : X) (v : S),
      r.curvatureTerm (Alternating.pull (θ x).inverse (B.curvature A x)) v = (3 : ℝ) • v) :
    Module.finrank ℝ (smoothKernel (B.push r.ρ) (r.operator θ B A)) = 0 := by
  rw [ker_of_curv r hB hθ hA hlc 0 (fun _ => map_zero _)]
  · change Module.finrank ℝ (ℝ ∙ (0 : X → S)) = 0
    rw [Submodule.span_zero_singleton, finrank_bot]
  · intro x v
    dsimp only
    rw [hR, map_smul, smul_eq_mul]
    by_cases h : v = 0
    · subst v
      exact ⟨by rw [map_zero, mul_zero], fun _ => ⟨0, (zero_smul ..).symm⟩⟩
    · have hp : 0 < 3 * r.g v v := mul_pos (by norm_num) (r.adj.gram.pos h)
      exact ⟨hp.le, fun hz => False.elim (hp.ne' hz)⟩

end Yamabe.Index.RoundAnchor

/-! ## Round sphere geometry with trivial twisting -/

namespace Yamabe.Index.RoundAnchor
open Manifolds Monopole Dirac RoundSphere Elliptic

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

section Ker

-- Exceptional case: curvature annihilates exactly the (trivial)
-- scalar direction in the source of the adjoint anti-self-dual block.

private theorem scalar_inv (k : SpinGaugeGroup) : scalarSymbol.ρ k (0, 1) = (0, 1) := by
  change (AntiSelfDual.selfDualRepresentation SpinGaugeGroup.rot 1 k (0 : DualityComponents ℝ), (1 : ℝ)) = _
  rw [map_zero]

private theorem scalar_pos (v : AntiSelfDual.Target ℝ) :
    let q := scalarSymbol.g v ((4 : ℝ) • v.1, 0)
    0 ≤ q ∧ (q = 0 → ∃ c : ℝ, v = c • ((0, 1) : AntiSelfDual.Target ℝ)) := by
  intro q
  by_cases hv : v.1 = 0
  · have hz : ((4 : ℝ) • v.1, 0) = (0 : AntiSelfDual.Target ℝ) := by rw [hv, smul_zero]; rfl
    constructor
    · unfold q
      rw [hz, map_zero]
    · intro _
      exact ⟨v.2, Prod.ext (by simpa only [Prod.smul_fst, smul_zero]) (by simp)⟩
  · have he : q = 4 * scalarSymbol.g (v.1, 0) (v.1, 0) := by
      change AntiSelfDual.targetGram (Gram.std ℝ) _ _ = _ * AntiSelfDual.targetGram (Gram.std ℝ) _ _
      rw [AntiSelfDual.targetGram_apply, AntiSelfDual.targetGram_apply]
      simp only [map_zero, add_zero, map_smul, smul_eq_mul]
    have hp : 0 < q := by
      rw [he]
      exact mul_pos (by norm_num) (scalarSymbol.adj.gram.pos
        (fun h => hv (congrArg Prod.fst h)))
    exact ⟨hp.le, fun hz => False.elim (hp.ne' hz)⟩

variable [ConnectedSpace X]
variable {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {A : Connection X SpinGaugeGroup}

private theorem dim_one
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.SmoothConnection ⊤ A)
    (hlc : LeviCivitaCompatible SpinGaugeGroup.rotRep θ B A)
    (hR : ∀ (x : X) (v : AntiSelfDual.Target ℝ),
      scalarSymbol.curvatureTerm (Alternating.pull (θ x).inverse (B.curvature A x)) v = ((4 : ℝ) • v.1, 0)) :
    Module.finrank ℝ (smoothKernel (B.push scalarSymbol.ρ) (scalarSymbol.operator θ B A)) = 1 := by
  rw [ker_of_curv scalarSymbol.toCliffordAction hB hθ hA hlc (0, 1) scalar_inv]
  · obtain ⟨x⟩ : Nonempty X := inferInstance
    exact finrank_span_singleton (fun h =>
      one_ne_zero (α := ℝ) (congrArg Prod.snd (congrFun h x)))
  · intro x v
    rw [hR]
    exact scalar_pos v

end Ker

variable {B : Bundle X SpinGaugeGroup}

section WB

variable (r : RoundGeometry B.rotationBundle)

-- Spin part of curvature in round coframe.
open scoped RealInnerProductSpace in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] in
private theorem rotation_curvature
    (hB : B.Regular ⊤) {A : Connection X SpinGaugeGroup} (hA : B.SmoothConnection ⊤ A)
    (hlc : Connection.push SpinGaugeGroup.rot A = r.solderForm.leviCivita B.rotationBundle) (x : X) (v w z : E4) :
    (SO4.gl.comp SpinGaugeGroup.rot).dLie
      (Alternating.pull (r.solderForm x).inverse (B.curvature A x) ![v,w]) z =
    ⟪w,z⟫ • v - ⟪v,z⟫ • w := by
  have hc : B.rotationBundle.curvature (r.solderForm.leviCivita B.rotationBundle) x = Alternating.map SpinGaugeGroup.rot.dLie (B.curvature A x) := by
    rw [← hlc]
    exact congrFun (Bundle.curvature_push SpinGaugeGroup.rot (hB.of_le le_top) (hA.of_le le_top)) x
  have hi := r.smoothSolder.isInvertible x
  have h := r.curv_lc x ((r.solderForm x).inverse v) ((r.solderForm x).inverse w) z
  rw [hc, Alternating.map_apply, hi.self_apply_inverse, hi.self_apply_inverse] at h
  have hp : (fun i => (r.solderForm x).inverse (![v,w] i)) =
      ![(r.solderForm x).inverse v, (r.solderForm x).inverse w] := by
    funext i
    fin_cases i <;> rfl
  rw [SmoothGroupHom.dLie_comp, Alternating.pull_apply, hp]
  exact h

variable (hB : B.Regular ⊤) [ConnectedSpace X]
variable {A : Connection X SpinGaugeGroup} (hA : B.SmoothConnection ⊤ A) (hlc : Connection.push SpinGaugeGroup.rot A = r.solderForm.leviCivita B.rotationBundle)
include hB hA hlc

private theorem scalar_index_aux : scalarSymbol.index B r.solderForm = 1 := by
  have hL : LeviCivitaCompatible SpinGaugeGroup.rotRep r.solderForm B A :=
    leviCivitaCompatible_of_push SO4.full SpinGaugeGroup.rot hB r.smoothSolder hlc
  have hR (x : X) := AntiSelfDual.rTerm_round SpinGaugeGroup.rot
    (1 : SpinGaugeGroup →G (ℝ ≃L[ℝ] ℝ)) _ (rotation_curvature r hB hA hlc x)
    (fun _ _ => by rw [SmoothGroupHom.dLie_one]; rfl)
  rw [scalarSymbol.index_kernel hB r.smoothSolder hA hlc,
      dim_one hB r.smoothSolder hA hL (fun x v => (hR x).2 v)]
  have hd := dim_zero scalarSymbol.flip.toCliffordAction hB r.smoothSolder hA hL
    (fun x v => (hR x).1 v)
  rw [CliffordPair.flip_ρ] at hd
  rw [hd]
  norm_num

private theorem matter_index_aux
    (hz : ∀ x, B.adjointGaugeBundle.curvature (Connection.push SpinGaugeGroup.adj A) x = 0) :
    spinorCliffordPair.index B r.solderForm = 0 := by
  have hL : LeviCivitaCompatible SpinGaugeGroup.rotRep r.solderForm B A :=
    leviCivitaCompatible_of_push SO4.full SpinGaugeGroup.rot hB r.smoothSolder hlc
  have hs (x : X) : r.solderForm.metric.scalar x / 4 = 3 := by
    change r.g.scalar x / 4 = _
    rw [r.scalar]
    norm_num
  have hR (x : X) (v : Spinor) := matter_lichnerowicz hB r.smoothSolder hA hL x (hz x) v
  have hd := dim_zero spinorCliffordPair.toCliffordAction hB r.smoothSolder hA hL (fun x v =>
    (hR x v).1.trans (congrArg (· • v) (hs x)))
  have hd' := dim_zero spinorCliffordPair.flip.toCliffordAction hB r.smoothSolder hA hL (fun x v =>
    (hR x v).2.trans (congrArg (· • v) (hs x)))
  rw [CliffordPair.flip_ρ] at hd'
  rw [spinorCliffordPair.index_kernel hB r.smoothSolder hA hlc, hd, hd', sub_self]

end WB

private theorem base_indices {P : Bundle X SO4} (r : RoundGeometry P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (ha : B.adjointGaugeBundle = 1) :
    scalarSymbol.index B r.solderForm = 1 ∧ spinorCliffordPair.index B r.solderForm = 0 := by
  subst P
  let := r.spherical.simplyConnectedSpace
  -- Lift round Levi-Civita to the combined bundle with zero gauge part.
  let A := joinConn (r.solderForm.leviCivita B.rotationBundle) 0
  have hA : B.SmoothConnection ⊤ A := by
    refine (Bundle.smoothConnection_joinConn_iff (hB.of_le le_top)).mpr
      ⟨r.smoothSolder.smoothConnection_leviCivita ⊤ SO4.full r.smoothBundle, ?_⟩
    rw [ha]
    exact fun _ => Bundle.smoothConnectionWithin_one_zero
  have hlc : Connection.push SpinGaugeGroup.rot A = r.solderForm.leviCivita B.rotationBundle := push_rot_joinConn _ _
  refine ⟨scalar_index_aux r hB hA hlc, matter_index_aux r hB hA hlc (fun x => ?_)⟩
  unfold A
  rw [ha, push_adj_joinConn]
  exact Bundle.curvatureWithin_zero_one

end Yamabe.Index.RoundAnchor

/-! ## Canonical bundle of charge zero -/

namespace Yamabe.Index
open Manifolds Monopole Dirac RoundSphere

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] {P : Bundle X SO4}

public theorem scalar_index (sp : RoundGeometry P) :
    scalarSymbol.index (sp.canonical 0) sp.solderForm = 1 :=
  (RoundAnchor.base_indices sp (sp.canonical_good 0) (sp.canonical_rot 0) sp.canonical_zero_adj).1

public theorem matter_index_zero_charge (sp : RoundGeometry P) :
    spinorCliffordPair.index (sp.canonical 0) sp.solderForm = 0 :=
  (RoundAnchor.base_indices sp (sp.canonical_good 0) (sp.canonical_rot 0) sp.canonical_zero_adj).2

end Yamabe.Index

end OAI
