module

public import OAI.Yamabe.Continuation.Resolvent
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.Bundle.MixedConnections
public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Sobolev.Order
import OAI.Yamabe.Continuation.ShiftSurjectivity
import OAI.Yamabe.Continuation.FunctionalCalculus
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.LaplacianOrthogonal
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianParallel
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# Resolvent estimates and smoothness
-/

public section
namespace Yamabe.Continuation.ResolventProbe

open ShiftedLaplacian
open Manifolds Sobolev

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable [FiniteDimensional ℝ (Lie G)]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ρ : G →G (V ≃L[ℝ] V)} {B C : Bundle X G} {ε : ℝ}
variable {g : Riemannian X} {A : Connection X G} {u v f : X → V}

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-! ## Maximum estimate and uniqueness -/

omit [FiniteDimensional ℝ V] in
private theorem norm_comparison (he : 0 ≤ ε) {p q : V} (h : inner ℝ p q ≤ 0) :
    ‖p‖ ≤ ‖p - ε • q‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right]
  refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos he h)))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ (Lie G)] in
/-- Maximum estimate at classical regularity. -/
theorem helm_max {c : ℝ}
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SmoothConnection 1 A) (he : 0 ≤ ε)
    (hu : (B.push ρ).SmoothSection 2 u)
    (hb : ∀ x, ‖Helmholtz (B.push ρ) g (Connection.push ρ A) ε u x‖ ≤ c) :
    ∀ x, ‖u x‖ ≤ c := by
  intro x
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn (Set.nonempty_of_mem (Set.mem_univ x))
    (hu.continuous_norm (B.isometric_push hρ)).continuousOn
  have hn := Bundle.laplacian_inner_nonpos_of_isLocalMax
    hρ (Boundaryless.inside y) ((hB y).of_le le_top) ((hg y).of_le le_top) (hA y) (hu y)
    (hy.isLocalMax Filter.univ_mem)
  exact (hy (Set.mem_univ x)).trans ((norm_comparison he hn).trans (hb y))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ (Lie G)] in
theorem R_bound {c : ℝ}
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SmoothConnection 1 A) (he : 0 ≤ ε)
    (hb : ∀ x, ‖f x‖ ≤ c) :
    ∀ x, ‖resolvent (B.push ρ) g (Connection.push ρ A) ε f x‖ ≤ c := by
  unfold resolvent
  split
  · next h =>
      exact helm_max hρ hB hg hA he h.choose_spec.1 (by rw [h.choose_spec.2]; exact hb)
  · intro x
    simpa using (norm_nonneg _).trans (hb x)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ (Lie G)] in
/-- Uniqueness of solutions. -/
private theorem unique
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SmoothConnection 1 A) (he : 0 ≤ ε)
    (hu : (B.push ρ).SmoothSection 2 u) (hv : (B.push ρ).SmoothSection 2 v)
    (h : Helmholtz (B.push ρ) g (Connection.push ρ A) ε u = Helmholtz (B.push ρ) g (Connection.push ρ A) ε v) :
    u = v := by
  have hsub : Helmholtz (B.push ρ) g (Connection.push ρ A) ε (u - v) =
      Helmholtz (B.push ρ) g (Connection.push ρ A) ε u - Helmholtz (B.push ρ) g (Connection.push ρ A) ε v := by
    funext x
    simp only [Helmholtz, Bundle.laplacian, Pi.sub_apply, Pi.smul_apply]
    have hP := (hB x).push ρ
    have hd := Bundle.SmoothConnectionWithin.push (hA x) ρ trivial uniqueDiffOnLeaves_univ ((hB x).of_le le_top)
    rw [Bundle.laplacianWithin_sub uniqueDiffOnLeaves_univ trivial (hP.of_le le_top) hd (hu x) (hv x), smul_sub]
    abel
  rw [h, sub_self] at hsub
  suffices h : ∀ x, ‖u x - v x‖ ≤ 0 by
    exact funext fun x => sub_eq_zero.mp (norm_le_zero_iff.mp (h x))
  exact helm_max (u := u - v) hρ hB hg hA he (hu.sub hv) (by rw [hsub]; simp)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ (Lie G)] in
/-- Left inverse at classical regularity. -/
theorem R_eq_of_helm
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SmoothConnection 1 A) (he : 0 ≤ ε)
    (hu : (B.push ρ).SmoothSection 2 u)
    (heq : Helmholtz (B.push ρ) g (Connection.push ρ A) ε u = f) :
    resolvent (B.push ρ) g (Connection.push ρ A) ε f = u := by
  unfold resolvent
  split
  · next h =>
      exact unique hρ hB hg hA he h.choose_spec.1 hu (h.choose_spec.2.trans heq.symm)
  · next h => exact False.elim (h ⟨u, hu, heq⟩)

/-! ## Gauge equivariance -/

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ (Lie G)] in
/-- Covariance (also for RHS which do not admit classical solutions). -/
theorem R_gauge
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SmoothConnection 1 A) (he : 0 ≤ ε)
    (hC : C.Regular ⊤) {k : X → G} (hk : B.SmoothBundleMap C 2 k) (f : X → V) :
    resolvent (C.push ρ) g (Connection.push ρ (B.gauge C k A)) ε (fun x => ρ (k x) (f x)) =
      fun x => ρ (k x) (resolvent (B.push ρ) g (Connection.push ρ A) ε f x) := by
  let Φ := fun u : X → V => fun x => ρ (k x) (u x)
  let D₁ := Helmholtz (B.push ρ) g (Connection.push ρ A) ε
  let D₂ := Helmholtz (C.push ρ) g (Connection.push ρ (B.gauge C k A)) ε
  have hi : Function.Injective Φ :=
    fun _ _ h => funext fun x => (ρ (k x)).injective (congrFun h x)
  have hequiv u (hu : (B.push ρ).SmoothSection 2 u) : D₂ (Φ u) = Φ (D₁ u) := by
    funext x
    unfold D₁ D₂ Φ Helmholtz
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [map_sub, map_smul, Bundle.laplacian_gauge ((hB x).of_le le_top) ((hC x).of_le le_top)
      (hA x) ((hk x).of_le (by decide)) (hu x)]
  rw [resolvent]
  split
  · next h =>
      let v := h.choose
      let u := fun x => (ρ (k x)).symm (v x)
      have hu : (B.push ρ).SmoothSection 2 u := (hk.push ρ).inv.cle_apply h.choose_spec.1
      have hv : Φ u = v := funext fun x => (ρ (k x)).apply_symm_apply _
      have hsol : D₁ u = f := hi ((hequiv u hu).symm.trans (by rw [hv]; exact h.choose_spec.2))
      rw [R_eq_of_helm hρ hB hg hA he hu hsol]
      exact hv.symm
  · next h =>
      rw [resolvent]
      split
      · next hu =>
          obtain ⟨u, hu, eq⟩ := hu
          exact False.elim (h ⟨Φ u, (hk.push ρ).cle_apply hu,
            (hequiv u hu).trans (congrArg Φ eq)⟩)
      · funext x; simp

/-! ## Sobolev inverse -/

variable {m : ℕ} [HighOrder m]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem smoothSection_h {P : VectorBundle X V} (hP : P.Regular ⊤) (u : P.SobolevSections m) :
    P.SmoothSection 2 u.val :=
  Bundle.SobolevSection.smoothSection u.property hP (by exact_mod_cast (show 2 + 4 ≤ m from
    le_trans (by decide) (high_order m)))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] [FiniteDimensional ℝ (Lie G)] in
private theorem chernSimons_one (hA : B.SobolevConnection m A) :
    B.SmoothConnection 1 A :=
  fun x => Bundle.SmoothConnectionWithin.of_le (hA x).smoothConnectionAt (by decide)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X] [FiniteDimensional ℝ (Lie G)] in
private theorem chernSimons_push (hB : B.Regular ⊤) (hA : B.SobolevConnection m A) :
    (B.push ρ).SobolevConnection m (Connection.push ρ A) :=
  fun x => (hA x).push (hB x) ρ

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [FiniteDimensional ℝ (Lie G)] in
private theorem helm_h
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SobolevConnection (m+1) A)
    {a : ℝ} (hea : ε * a = 1) (u : (B.push ρ).SobolevSections (m+2)) :
    Helmholtz (B.push ρ) g (Connection.push ρ A) ε u.val =
      ε • (op (B.push ρ) m g (Connection.push ρ A) a u).val := by
  rw [op_val (hB.push ρ) hg (chernSimons_push hB hA), D, smul_sub, smul_smul, hea, one_smul]
  rfl

section Inverse

variable (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
  (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SobolevConnection (m+1) A)
include hρ hB hg hA

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ (Lie G)] in
private theorem injective_op {a : ℝ} (ha : 0 < a) :
    Function.Injective (op (B.push ρ) m g (Connection.push ρ A) a) := by
  intro u v heq
  apply HilbertSections.val_injective
  have hP := hB.push ρ
  refine unique hρ hB hg (chernSimons_one hA) (inv_pos.mpr ha).le (smoothSection_h hP u) (smoothSection_h hP v) ?_
  rw [helm_h hB hg hA (inv_mul_cancel₀ ha.ne'), helm_h hB hg hA (inv_mul_cancel₀ ha.ne'), heq]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ (Lie G)] in
private theorem invertible_op {a : ℝ} (ha : 0 < a) :
    (op (B.push ρ) m g (Connection.push ρ A) a).IsInvertible := by
  obtain ⟨A₀, h₀⟩ := hB.exists_conn
  have h₀' : (B.push ρ).SmoothConnection ⊤ (Connection.push ρ A₀) :=
    fun x => Bundle.SmoothConnectionWithin.push (h₀ x) ρ trivial uniqueDiffOnLeaves_univ ((hB x).of_le le_top)
  obtain ⟨b, hb, hs⟩ := exists_surjective (hB.push ρ) hg h₀' m
  exact invertible_of_compact_diff (injective_op hρ hB hg hA ha)
    ⟨injective_op hρ hB hg h₀.cSob hb, hs⟩
    (compact_op_sub (hB.push ρ) hg h₀'.cSob (chernSimons_push hB hA) b a)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ (Lie G)] in
private theorem sobolev_formula (he : 0 < ε) (hf : (B.push ρ).SobolevSection m f) :
    let u := (op (B.push ρ) m g (Connection.push ρ A) ε⁻¹).inverse
      (ε⁻¹ • (B.push ρ).toSobolev m f)
    resolvent (B.push ρ) g (Connection.push ρ A) ε f = u.val ∧
      Helmholtz (B.push ρ) g (Connection.push ρ A) ε u.val = f := by
  intro u
  suffices h : Helmholtz (B.push ρ) g (Connection.push ρ A) ε u.val = f from
    ⟨R_eq_of_helm hρ hB hg (chernSimons_one hA) he.le (smoothSection_h (hB.push ρ) u) h, h⟩
  unfold u
  rw [helm_h hB hg hA (mul_inv_cancel₀ he.ne'),
    (invertible_op hρ hB hg hA (inv_pos.mpr he)).self_apply_inverse]
  change ε • ε⁻¹ • ((B.push ρ).toSobolev m f).val = _
  rw [smul_inv_smul₀ he.ne', Bundle.val_toSobolev hf]

end Inverse

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ (Lie G)] in
/-- Sobolev inverse. -/
theorem R_solution
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SobolevConnection (m+1) A) (he : 0 < ε)
    (hf : (B.push ρ).SobolevSection m f) :
    (B.push ρ).SobolevSection (m+2) (resolvent (B.push ρ) g (Connection.push ρ A) ε f) ∧
      Helmholtz (B.push ρ) g (Connection.push ρ A) ε
        (resolvent (B.push ρ) g (Connection.push ρ A) ε f) = f := by
  have h := sobolev_formula hρ hB hg hA he hf
  rw [h.1]
  exact ⟨HilbertSections.property _, h.2⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Smooth dependence on parameters, including the base metric. -/
theorem R_mix {T : Type} [TopologicalSpace T] [Space T]
    {g : T → Riemannian X} {A : T → Connection X G} {f : T → X → V}
    (hρ : ∀ k z, ‖ρ k z‖ = ‖z‖)
    (hB : B.Regular ⊤)
    (hg : ((tangentBundle X).pull Prod.snd).SmoothFiberMetric ⊤ (fun z => g z.1 z.2))
    (hA : ∀ t x, B.MixedConnection ⊤ (m+1) A t x) (he : 0 < ε)
    (hf : ∀ t x, (B.push ρ).MixedSection ⊤ m f t x) :
    ∀ t x, (B.push ρ).MixedSection ⊤ (m+2)
      (fun s => resolvent (B.push ρ) (g s) (Connection.push ρ (A s)) ε (f s)) t x := by
  intro t x
  let P := B.push ρ
  let u := fun s => (op P m (g s) (Connection.push ρ (A s)) ε⁻¹).inverse
    (ε⁻¹ • P.toSobolev m (f s))
  have hP : P.Regular ⊤ := hB.push ρ
  have hf' s := (Bundle.mixedSection_iff hP).mp (hf s)
  have hg' s : (g s).SmoothMetric ⊤ :=
    fun y => (hg (s,y)).comp (smoothWithin_const.prodMk smoothWithin_id) (fun _ _ => trivial)
  have hA' s : B.SobolevConnection (m+1) (A s) := fun y => (hA s y).slice
  have hu : SmoothAt ⊤ u t :=
    ((smoothAt_op hP (fun s y => hg (s,y)) (fun s y => (hA s y).push (hB y) ρ) ε⁻¹ t).clm_inverse
      (invertible_op hρ hB (hg' t) (hA' t) (inv_pos.mpr he))).clm_apply
        ((hf' t).2.const_smul _)
  have heq : (fun s => resolvent (B.push ρ) (g s) (Connection.push ρ (A s)) ε (f s)) =
      fun s => (u s).val :=
    funext fun s => (sobolev_formula hρ hB (hg' s) (hA' s) he (hf' s).1.self_of_nhds).1
  rw [heq]
  exact (Bundle.smoothAt_iff_mixedSection hP).mp hu x

end Yamabe.Continuation.ResolventProbe

end
end OAI
