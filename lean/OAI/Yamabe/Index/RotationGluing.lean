module

public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Module
public import OAI.Yamabe.Dirac.SymbolClutching
public import OAI.Yamabe.Index.BundleEquivalence
import OAI.Yamabe.Clutching.CanonicalBundle
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

public section
noncomputable section

namespace Yamabe.Index.BlockRotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def c (r : ℝ) := 1 - r * r
private def s (r : ℝ) := 2 * r - r * r * r

private def path (r : ℝ) : (E × E) ≃L[ℝ] (E × E) where
  toFun x := (c r • x.1 - r • x.2, s r • x.1 + c r • x.2)
  invFun x := (c r • x.1 + r • x.2, c r • x.2 - s r • x.1)
  map_add' x y := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; module)
    (by simp only [Prod.fst_add, Prod.snd_add]; module)
  map_smul' a x := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module)
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module)
  left_inv x := Prod.ext (by dsimp only [c, s]; module) (by dsimp only [c, s]; module)
  right_inv x := Prod.ext (by dsimp only [c, s]; module) (by dsimp only [c, s]; module)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Over the north hemisphere, conjugate the block rotation using `A`
on the first summand. At r=0 this is independent of `A`. -/
def north (r : ℝ) (A : E ≃L[ℝ] E) : (E × E) ≃L[ℝ] (E × E) :=
  (A.prodCongr (ContinuousLinearEquiv.refl _ _)).trans ((path r).trans (
    A.symm.prodCongr (ContinuousLinearEquiv.refl _ _)))

/-- Over the south hemisphere, first change frame using `B⁻¹` on the
second summand, then rotate, then use `B` on the first. -/
def south (r : ℝ) (B : E ≃L[ℝ] E) : (E × E) ≃L[ℝ] (E × E) :=
  ((ContinuousLinearEquiv.refl _ _).prodCongr B.symm).trans ((path r).trans (
    B.prodCongr (ContinuousLinearEquiv.refl _ _)))

lemma north_apply (r : ℝ) (A : E ≃L[ℝ] E) (x : E × E) :
    north r A x = ((1 - r * r) • x.1 - r • A.symm x.2,
      (2 * r - r * r * r) • A x.1 + (1 - r * r) • x.2) := by
  change (A.symm (_ • A x.1 - _ • x.2), _) = _
  rw [map_sub, map_smul, map_smul, A.symm_apply_apply]
  rfl

lemma south_apply (r : ℝ) (B : E ≃L[ℝ] E) (x : E × E) :
    south r B x = ((1 - r * r) • B x.1 - r • x.2,
      (2 * r - r * r * r) • x.1 + (1 - r * r) • B.symm x.2) := by
  change (B (_ • x.1 - _ • B.symm x.2), _) = _
  rw [map_sub, map_smul, map_smul, B.apply_symm_apply]
  rfl

lemma north_zero (A A' : E ≃L[ℝ] E) : north 0 A = north 0 A' := by
  apply DFunLike.ext _ _ fun x => ?_
  simp [north_apply]

lemma south_one (B B' : E ≃L[ℝ] E) : south 1 B = south 1 B' := by
  apply DFunLike.ext _ _ fun x => ?_
  simp [south_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma north_intertwine (L : E →L[ℝ] F) {A : E ≃L[ℝ] E} {A' : F ≃L[ℝ] F}
    (h : ∀ x, A' (L x) = L (A x)) (r : ℝ) (x : E × E) :
    north r A' (Prod.map L L x) = Prod.map L L (north r A x) := by
  have hinv (y) : A'.symm (L y) = L (A.symm y) :=
    A'.injective (by rw [A'.apply_symm_apply, h, A.apply_symm_apply])
  simp only [north_apply, Prod.map, map_add, map_sub, map_smul, h, hinv]

lemma south_intertwine (L : E →L[ℝ] F) {A : E ≃L[ℝ] E} {A' : F ≃L[ℝ] F}
    (h : ∀ x, A' (L x) = L (A x)) (r : ℝ) (x : E × E) :
    south r A' (Prod.map L L x) = Prod.map L L (south r A x) := by
  have hinv (y) : A'.symm (L y) = L (A.symm y) :=
    A'.injective (by rw [A'.apply_symm_apply, h, A.apply_symm_apply])
  simp only [south_apply, Prod.map, map_add, map_sub, map_smul, h, hinv]

/-- Compatibility equation, abstracted slightly: transition on the first
input summand is `T`, on the second `U`, while on output summands they are
`V` and `W`, with `T=WA, V=BT, U=BW`. -/
lemma south_glue (r : ℝ) (A B T U V W : E ≃L[ℝ] E)
    (t : ∀ x, T x = W (A x)) (v : ∀ x, V x = B (T x)) (u : ∀ x, U x = B (W x))
    (x : E × E) :
    south r B (Prod.map T U x) = Prod.map V W (north r A x) := by
  simp only [Prod.map, north_apply, south_apply, map_sub, map_add, map_smul, u, v, t,
    B.symm_apply_apply, A.apply_symm_apply]

end Yamabe.Index.BlockRotation

end
end
end OAI

namespace OAI

noncomputable section
namespace Yamabe.Index.BlockRotation
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

section Smooth

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [TopologicalSpace X] [Space X]
variable {U V : Set X} {r : X → ℝ} {A : X → E ≃L[ℝ] E} {x : X} {n : ℕ∞}

private theorem smoothAt_north (hr : SmoothAt n r x) (h : SmoothAt n A x) :
    SmoothAt n (fun y ↦ north (r y) (A y)) x := by
  rw [smoothAt_cle_iff]
  have c : SmoothAt n (fun y ↦ 1 - r y * r y) x := smoothAt_const.sub (hr.mul hr)
  have s : SmoothAt n (fun y ↦ 2 * r y - r y * r y * r y) x :=
    (smoothAt_const.mul hr).sub ((hr.mul hr).mul hr)
  have f := smoothAt_const (n := n) (x := x) (y := ContinuousLinearMap.fst ℝ E E)
  have g := smoothAt_const (n := n) (x := x) (y := ContinuousLinearMap.snd ℝ E E)
  have a₁ := (c.smul f).sub (hr.smul (h.cle_symm.cle_coe.clm_comp g))
  have a₂ := (s.smul (h.cle_coe.clm_comp f)).add (c.smul g)
  refine (a₁.clm_prod a₂).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact ContinuousLinearMap.ext (north_apply _ _)

/-- Smoothness over north patch U. No regularity assumption on A off overlap. -/
theorem smoothOn_north (u : IsOpen U) (v : IsOpen V)
    (hr : Smooth n r) (off : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, r y = 0) (h : SmoothOn n A (U ∩ V)) :
    SmoothOn n (fun y ↦ north (r y) (A y)) U := by
  intro x hx
  apply SmoothAt.smoothWithin
  by_cases hy : x ∈ V
  · exact smoothAt_north (hr x) (h.smoothAt ((u.inter v).mem_nhds ⟨hx, hy⟩))
  refine smoothAt_const (y := north 0 (A x)) |>.congr_of_eventuallyEq ?_
  filter_upwards [off x hy] with y e
  rw [e]
  exact north_zero _ _

private theorem smoothAt_south (hr : SmoothAt n r x) (h : SmoothAt n A x) :
    SmoothAt n (fun y ↦ south (r y) (A y)) x := by
  rw [smoothAt_cle_iff]
  have c : SmoothAt n (fun y ↦ 1 - r y * r y) x := smoothAt_const.sub (hr.mul hr)
  have s : SmoothAt n (fun y ↦ 2 * r y - r y * r y * r y) x :=
    (smoothAt_const.mul hr).sub ((hr.mul hr).mul hr)
  have f := smoothAt_const (n := n) (x := x) (y := ContinuousLinearMap.fst ℝ E E)
  have g := smoothAt_const (n := n) (x := x) (y := ContinuousLinearMap.snd ℝ E E)
  have a₁ := (c.smul (h.cle_coe.clm_comp f)).sub (hr.smul g)
  have a₂ := (s.smul f).add (c.smul (h.cle_symm.cle_coe.clm_comp g))
  refine (a₁.clm_prod a₂).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact ContinuousLinearMap.ext (south_apply _ _)

/-- Smoothness over south patch V. No regularity assumption on A off overlap. -/
theorem smoothOn_south (u : IsOpen U) (v : IsOpen V)
    (hr : Smooth n r) (off : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, r y = 1) (h : SmoothOn n A (U ∩ V)) :
    SmoothOn n (fun y ↦ south (r y) (A y)) V := by
  intro x hx
  apply SmoothAt.smoothWithin
  by_cases hy : x ∈ U
  · exact smoothAt_south (hr x) (h.smoothAt ((u.inter v).mem_nhds ⟨hy, hx⟩))
  refine smoothAt_const (y := south 1 (A x)) |>.congr_of_eventuallyEq ?_
  filter_upwards [off x hy] with y e
  rw [e]
  exact south_one _ _

end Smooth

section Gauge

open Monopole Clutching

variable (k l : Fin 3 → ℤ) (q : Sp1)

/-- The gauge part of the `combinedClutch` clutch map. -/
def gamma : SpinGaugeGroup := SpinGaugeGroup.gauge (GaugeGroup.proj (clutchLift k q))

theorem smooth_gamma : Smooth ⊤ (gamma k) := by
  have h : Smooth ⊤ (clutchLift k) := CoveringGaugeGroup.smooth_iff.mpr ⟨fun i => smooth_id.gzpow (-k i), smooth_const⟩
  exact SpinGaugeGroup.gauge.smooth.comp (GaugeGroup.proj.smooth.comp h)

theorem rot_gamma (x : E4) : SpinGaugeGroup.rotRep (gamma k q) x = x := by
  change SO4.gl (SpinGaugeGroup.rot (SpinGaugeGroup.gauge _)) x = x
  rw [SpinGaugeGroup.rot_gauge, map_one]
  rfl

private theorem clutchLift_sum : clutchLift (k + l) q = clutchLift l q * clutchLift k q := by
  apply CoveringGaugeGroup.ext
  · intro i
    change q ^ (-(k i + l i)) = q ^ (-(l i)) * q ^ (-(k i))
    rw [← zpow_add, neg_add_rev]
  · exact (mul_one _).symm

private theorem clutchLift_zero : clutchLift 0 q = 1 :=
  mul_left_cancel (a := clutchLift 0 q) (by rw [← clutchLift_sum, zero_add, mul_one])

private theorem combine : combinedClutch (k + l) q = gamma l q * combinedClutch k q := by
  unfold combinedClutch gamma
  rw [clutchLift_sum, map_mul, ← SpinGaugeGroup.proj_inr, ← map_mul SpinGaugeGroup.proj]
  apply congrArg SpinGaugeGroup.proj
  exact Prod.ext (one_mul _).symm rfl

private theorem split : combinedClutch k q = combinedClutch 0 q * gamma k q := by
  unfold combinedClutch gamma
  rw [clutchLift_zero, map_one, SpinGaugeGroup.proj_inl, SpinGaugeGroup.spin_mul_gauge]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compatibility of the north and south maps with both source and
target clutch maps (take `R` to be source resp. target representation). -/
theorem glue (r : ℝ) (R : SpinGaugeGroup →G (E ≃L[ℝ] E)) (x : E × E) :
    south r (R (gamma l q)) (Prod.map (R (combinedClutch k q)) (R (combinedClutch l q)) x)
      = Prod.map (R (combinedClutch (k + l) q)) (R (combinedClutch 0 q))
          (north r (R (gamma k q)) x) := by
  apply south_glue
  · intro y
    rw [split k, map_mul]
    rfl
  · intro y
    rw [combine, map_mul]
    rfl
  · intro y
    have h := combine 0 l q
    rw [zero_add] at h
    rw [h, map_mul]
    rfl

end Gauge

public section
open Monopole RoundSphere

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] {P : Bundle X SO4}

omit [Boundaryless X] [MeasurableSpace X] [BorelSpace X] in
/-- Rotate the sum of two clutch symbols. -/
theorem varTest (sp : RoundGeometry P) (r : SymbolData E F) (k l : Fin 3 → ℤ) :
    ((r.symbolModel k).prod (r.symbolModel l)).BundleEquivalence ((r.symbolModel (k + l)).prod (r.symbolModel 0)) sp := by
  have u : IsOpen sp.positiveChart.region := isClosed_singleton.isOpen_compl
  have v : IsOpen sp.negativeChart.region := isClosed_singleton.isOpen_compl
  obtain ⟨w, hw, supp, w₁, -⟩ := cutoff ⊤ u.isClosed_compl
    (fun x hx => v.mem_nhds ((sp.cover x).resolve_left hx))
  have w₀ (x) (hx : x ∉ sp.negativeChart.region) : w =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hx (supp h)

  let g (m : Fin 3 → ℤ) (x : X) := gamma m (sp.eqQuat x)
  have hg (m) : SmoothOn ⊤ (g m) (sp.positiveChart.region ∩ sp.negativeChart.region) :=
    (smooth_gamma m).comp_smoothOn sp.eqQuat_so
  have eqv (m x v z) : r.τ (g m x) (r.σ v z) = r.σ v (r.ρ (g m x) z) := by
    dsimp only [g]
    rw [← r.adj.equiv, rot_gamma]

  refine ⟨fun x => north (w x) (r.ρ (g k x)), fun x => north (w x) (r.τ (g k x)),
    fun x => south (w x) (r.ρ (g l x)), fun x => south (w x) (r.τ (g l x)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact smoothOn_north u v hw w₀ (r.ρ.smooth.comp_smoothOn (hg k))
  · exact smoothOn_north u v hw w₀ (r.τ.smooth.comp_smoothOn (hg k))
  · exact smoothOn_south u v hw w₁ (r.ρ.smooth.comp_smoothOn (hg l))
  · exact smoothOn_south u v hw w₁ (r.τ.smooth.comp_smoothOn (hg l))
  · exact fun x _ v z => (north_intertwine (r.σ v) (eqv k x v) (w x) z).symm
  · exact fun x _ v z => (south_intertwine (r.σ v) (eqv l x v) (w x) z).symm
  · exact fun x _ z => (glue k l (sp.eqQuat x) (w x) r.ρ z).symm
  · exact fun x _ z => (glue k l (sp.eqQuat x) (w x) r.τ z).symm

end
end Yamabe.Index.BlockRotation

end

end OAI
