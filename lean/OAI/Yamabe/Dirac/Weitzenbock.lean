module
public import OAI.Yamabe.Dirac.LowerOrderTerms
public import OAI.Yamabe.Dirac.Covariance
public import OAI.Yamabe.Dirac.LeviCivita
public import OAI.Yamabe.Manifolds.LaplacianOperators
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.LaplacianCurvature
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.BundleTangentFrame
import Mathlib.Tactic.Module
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Dirac.OppositeChirality

namespace OAI

/-!
# Weitzenböck formulas
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)} {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {ς : E →L[ℝ] T →L[ℝ] S}
  {P : Bundle X K} {A : Connection X K} {θ : Solder X E} {s : Set X} {x : X}
  [RegularModel X ⊤]
  {v : X → S}

open ContinuousLinearMap

/-! ## Parallel contraction -/

omit [LieGroup K] [FiniteDimensional ℝ S] [TopologicalSpace X] [Space X] in
private lemma fr_push (ρ : K →G (S ≃L[ℝ] S)) (hP : P.frame x x = 1) :
    (P.push ρ).frame x x = 1 := by rw [Bundle.frame_push, hP, map_one]

omit [FiniteDimensional ℝ F] in
private lemma cov_intertwiner (ρ : K →G (S ≃L[ℝ] S)) (τ : K →G (T ≃L[ℝ] T))
    (L : S →L[ℝ] T) (hL : ∀ k w, L (ρ k w) = τ k (L w))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (hv : (P.push ρ).SmoothSectionWithin 1 v s x) (z : F) :
    (P.push τ).covariantDerivativeWithin (Connection.push τ A) (fun y ↦ L (v y)) s x z =
      L ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x z) := by
  have h : ((P.push ρ).hom (P.push τ)).SmoothSectionWithin 1 (fun _ ↦ L) s x :=
    Bundle.smoothSectionWithin_intertwiner (fun y ↦ hL (P.frame x y))
  rw [Bundle.covariantDerivativeWithin_apply hx hs (fr_push ρ hP) (fr_push τ hP) h hv (Connection.push ρ A),
    Bundle.covariantDerivativeWithin_equiv P A ρ τ s L hL, Pi.zero_apply, zero_apply, zero_apply, zero_add]

/-- First differentiate with respect to the *outer* connection, with an
arbitrary one-form a on the inside. -/
private lemma cov_contract (he : EquivariantSymbol rot ρ τ σ)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    (hθ : Solder.RegularWithin (P.push rot) 1 θ s x)
    (hlc : LeviCivitaCompatibleWithin rot θ P A s x)
    {a : X → F →L[ℝ] S} (ha : ((tangentBundle X).hom (P.push ρ)).SmoothSectionWithin 1 a s x) (z : F) :
    (P.push τ).covariantDerivativeWithin (Connection.push τ A) (fun y ↦ contract σ (θ y) (a y)) s x z =
      contract σ (θ x) ((P.push ρ).derivativeOneFormWithin θ.metric (Connection.push ρ A) a s x z) := by
  have hi := hθ.1.clm_inverse (hθ.2.self_of_nhdsWithin (mem_insert _ _))
  have hb := ha.clm_comp hi
  have hL : ∀ k w, contractSymbol σ (rot.arrowGL ρ k w) = τ k (contractSymbol σ w) := by
    intro k w
    apply he.contractSymbol_map
    intro; simp
  have hp : P.push (rot.arrowGL ρ) = (P.push rot).hom (P.push ρ) := rfl
  have hA : Connection.push (rot.arrowGL ρ) A =
      VectorConnection.hom (Connection.push rot A) (Connection.push ρ A) := by
    funext y
    ext d w e
    rw [Connection.push, comp_apply, SmoothGroupHom.dLie_arrowGL, VectorConnection.hom_apply]
    rfl
  rw [← hp] at hb
  simp only [contract_apply]
  rw [cov_intertwiner _ _ _ hL hx hs hP hb, hp, hA,
    Bundle.covariantDerivativeWithin_comp hx hs (fr_push rot hP) (tangentBundle_frame_self x) (fr_push ρ hP)
      ha hi _ (θ.metric.leviCivitaWithin s),
    hlc.inverse hx hs hP hθ, zero_apply, comp_zero, add_zero]
  rfl

/-- Symbol contraction is parallel. -/
theorem EquivariantSymbol.covDW_contract (he : EquivariantSymbol rot ρ τ σ)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (hθ : Solder.RegularWithin (P.push rot) 1 θ s x)
    (hlc : LeviCivitaCompatibleWithin rot θ P A s x) :
    (((tangentBundle X).hom (P.push ρ)).hom (P.push τ)).covariantDerivativeWithin
      (VectorConnection.hom (VectorConnection.hom (θ.metric.leviCivitaWithin s) (Connection.push ρ A)) (Connection.push τ A))
      (fun y ↦ contract σ (θ y)) s x = 0 := by
  have hfr : ((tangentBundle X).hom (P.push ρ)).frame x x = 1 := by
    rw [Bundle.frame_hom, tangentBundle_frame_self, fr_push ρ hP]
    ext
    rfl
  have hc := he.vw_contract hθ.1 (hθ.2.self_of_nhdsWithin (mem_insert _ _))
  apply ContinuousLinearMap.ext; intro z
  rw [zero_apply]
  apply Bundle.covariantDerivativeWithin_eq_of_apply hx hs hfr (fr_push τ hP) hc
  intro a ha
  rw [zero_apply, zero_add]
  exact cov_contract he hx hs hP hθ hlc ha z

/-! ## Squaring -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
private lemma law (hc : Clifford σ ς) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) :
    CliffordIndex.Law (fun i ↦ σ (b i)) (fun i ↦ ς (b i)) := by
  intro i j v
  rw [hc.polarize, orthonormal_iff_ite.mp b.orthonormal, ← mul_smul, neg_mul, neg_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma pull_pair (θ : E →L[ℝ] F)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Alternating F V 2) (u v : E) :
    Alternating.pull θ f ![u,v] = f ![θ u,θ v] := by
  rw [Alternating.pull_apply]
  exact congrArg f (funext fun i ↦ by fin_cases i <;> rfl)

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
private lemma square_contract (hc : Clifford σ ς)
    {g : Gram F} {θ : F →L[ℝ] E} (hi : IsGramIso g (Gram.std E) θ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : V →L[ℝ] S →L[ℝ] S} {f : Alternating F V 2} {v : S}
    {a : F →L[ℝ] V} {d : F →L[ℝ] S}
    {H H' : F →L[ℝ] F →L[ℝ] S} {L : F →L[ℝ] T}
    (hc₁ : ∀ i j, w (f ![i,j]) v = H i j - H j i)
    (hc₂ : ∀ i j, H' i j = H i j - w (a i) (d j))
    (hL : ∀ i, L i = contract σ θ (H' i)) :
    contract ς θ L = -g.trace H +
      curvatureTerm σ ς w (Alternating.pull θ.inverse f) v -
      twistTerm σ ς w (a ∘L θ.inverse) (d ∘L θ.inverse) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [(hi.frame b).trace, curvatureTerm_apply b, twistTerm_apply b]
  simp only [contract_apply_sum b, hL, map_sum, hc₂, map_sub, Finset.sum_sub_distrib,
    pull_pair, comp_apply]
  let e := fun i ↦ θ.inverse (b i)
  exact congrArg (· - _) ((law hc b).weitz (fun i j ↦ H (e i) (e j)) _
    (fun i j ↦ hc₁ (e i) (e j)))

omit [FiniteDimensional ℝ F] [RegularModel X ⊤] in
private lemma diffOneW_change (A B : Connection X K) (g : Riemannian X) (d : X → F →L[ℝ] S)
    (i j : F) :
    (P.push ρ).derivativeOneFormWithin g (Connection.push ρ B) d s x i j =
      (P.push ρ).derivativeOneFormWithin g (Connection.push ρ A) d s x i j -
      ρ.dLie ((A x - B x) i) (d x j) := by
  simp only [Bundle.derivativeOneFormWithin, Bundle.covariantDerivativeWithin, Connection.push, add_apply, flip_apply,
    VectorConnection.hom_apply, comp_apply, sub_apply, map_sub]
  abel

/-- Mixed connections: inner Dirac with possibly non-Levi-Civita twist,
outer with compatible connection. The correction is bilinear in the
connection difference (no derivatives) and covariant derivative. -/
theorem weitzenbock_mixed (he : EquivariantSymbol rot ρ τ σ) (hc : Clifford σ ς)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 2 s x)
    (hθ : Solder.RegularWithin (P.push rot) 2 θ s x)
    (hA : P.SmoothConnectionWithin 1 A s x)
    {B : Connection X K} (hlc : LeviCivitaCompatibleWithin rot θ P B s x)
    (hv : (P.push ρ).SmoothSectionWithin 2 v s x) :
    operatorWithin ς θ τ P B (operatorWithin σ θ ρ P A v s) s x =
      -(P.push ρ).laplacianWithin θ.metric (Connection.push ρ A) v s x +
        curvatureTerm σ ς ρ.dLie (Alternating.pull (θ x).inverse (P.curvatureWithin A s x)) (v x) -
        twistTerm σ ς ρ.dLie
          ((A x - B x) ∘L (θ x).inverse)
          ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x ∘L (θ x).inverse) := by
  have hi : IsGramIso (θ.metric x) (Gram.std E) (θ x) :=
    .of_pull _ (hθ.2.self_of_nhdsWithin (mem_insert _ _))
  have ht : Solder.RegularWithin (P.push rot) 1 θ s x :=
    ⟨hθ.1.of_le (by decide), hθ.2⟩
  have hp := hP.push ρ
  have ha := hA.push ρ hx hs (hP.of_le (by decide))
  unfold Bundle.laplacianWithin Bundle.covariantDivergenceWithin operatorWithin
  refine square_contract hc hi ?_ (diffOneW_change A B _ _) ?_
  · intro i j
    have hg := rw_metric he.orth hθ
    have hz := (Bundle.hessianWithin_skew hs hx hp (hg.of_le (by decide)) ha hv i j).symm
    rw [Bundle.curvatureWithin_push ρ hx hs hP hA] at hz
    exact hz
  · intro z
    exact cov_contract he hx hs hP.self ht hlc (ha.covariantDerivativeWithin hx hs hp hv) z

/-- Dirac square: negative Laplacian plus Clifford curvature term. -/
theorem weitzenbock (he : EquivariantSymbol rot ρ τ σ) (hc : Clifford σ ς)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 2 s x)
    (hθ : Solder.RegularWithin (P.push rot) 2 θ s x)
    (hA : P.SmoothConnectionWithin 1 A s x)
    (hlc : LeviCivitaCompatibleWithin rot θ P A s x)
    (hv : (P.push ρ).SmoothSectionWithin 2 v s x) :
    operatorWithin ς θ τ P A (operatorWithin σ θ ρ P A v s) s x =
      -(P.push ρ).laplacianWithin θ.metric (Connection.push ρ A) v s x +
        curvatureTerm σ ς ρ.dLie (Alternating.pull (θ x).inverse (P.curvatureWithin A s x)) (v x) := by
  rw [weitzenbock_mixed he hc hx hs hP hθ hA hlc hv,
    sub_self, zero_comp, map_zero, zero_apply, sub_zero]

/-- Global Dirac square for a smooth connection. -/
theorem CliffordAction.weitzenbock (r : CliffordAction rot S T)
    (hP : P.Regular ⊤)
    (hθ : Solder.Regular (P.push rot) ⊤ θ)
    (hA : P.SmoothConnection ⊤ A)
    (hlc : LeviCivitaCompatible rot θ P A)
    (hv : (P.push r.ρ).SmoothSectionAt 2 v x) :
    r.neg θ P A (r.operator θ P A v) x =
      -(P.push r.ρ).laplacian θ.metric (Connection.push r.ρ A) v x +
        r.curvatureTerm (Alternating.pull (θ x).inverse (P.curvature A x)) (v x) := by
  have ht : Solder.RegularWithin (P.push rot) 2 θ univ x :=
    ⟨Bundle.SmoothSectionWithin.of_le (hθ x).1 le_top, (hθ x).2⟩
  exact Yamabe.Dirac.weitzenbock r.sym r.cliff (mem_univ _) uniqueDiffOnLeaves_univ
    (Bundle.RegularWithin.of_le (hP x) le_top) ht (Bundle.SmoothConnectionWithin.of_le (hA x) le_top) (hlc x) hv

/-! ## Spin curvature -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
private lemma cliff_curvature {g : Riemannian X} (hg : Riemannian.SmoothMetricWithin 2 g s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hc : Clifford σ ς) (hc' : Clifford ς σ)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {e : ι → F}
    (he : IsGramFrame (g x) e) (v : S) :
    (∑ i, ∑ j, ∑ k, ∑ l, g x (g.curvatureWithin s x (e i) (e j) (e k)) (e l) •
      ς (b i) (σ (b j) (ς (b k) (σ (b l) v)))) =
      (2 : ℝ) • (g.scalarWithin s x • v) := by
  classical
  have sc : g.scalarWithin s x =
      ∑ i, ∑ j, g x (g.curvatureWithin s x (e i) (e j) (e j)) (e i) := by
    simp only [Riemannian.scalarWithin, he.trace, Riemannian.ricciWithin, comp_apply, map_sum, sum_apply]
  rw [sc]
  refine (law hc b).riemann (law hc' b) _ ?_ ?_ ?_ v
  · intro i j k l
    rw [Riemannian.curvatureWithin_swap, neg_apply, map_neg, neg_apply]
  · intro i j k l
    rw [hg.curvatureWithin_skew hx hs, he.isGram.symm]
  · intro i j k l
    rw [← add_apply, ← map_add, ← add_apply, ← map_add, hg.curvatureWithin_cyclic hx hs,
      map_zero, zero_apply]

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
/-- Lichnerowicz contraction for spin curvature. Applies also in a larger
structure group: take just the spin part of its Lie action as w.
No equivariance hypothesis on w is needed here. -/
theorem lichnerowicz (ho : ∀ k e f, ⟪rot k e, rot k f⟫ = ⟪e,f⟫)
    (hc : Clifford σ ς) (hc' : Clifford ς σ)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 2 s x)
    (hθ : Solder.RegularWithin (P.push rot) 2 θ s x)
    (hA : P.SmoothConnectionWithin 1 A s x)
    (hlc : ∀ᶠ y in 𝓝[s] x, LeviCivitaCompatibleWithin rot θ P A s y)
    (w : Lie K →L[ℝ] S →L[ℝ] S)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hw : ∀ X a, w X a = (4 : ℝ)⁻¹ • ∑ i, ∑ j,
      ⟪rot.dLie X (b i), b j⟫ • ς (b i) (σ (b j) a))
    (a : S) :
    curvatureTerm σ ς w (Alternating.pull (θ x).inverse (P.curvatureWithin A s x)) a =
      (θ.metric.scalarWithin s x / 4) • a := by
  let e := fun i ↦ (θ x).inverse (b i)
  have hi : IsGramIso (θ.metric x) (Gram.std E) (θ x) :=
    .of_pull _ (hθ.2.self_of_nhdsWithin (mem_insert _ _))
  have he : IsGramFrame (θ.metric x) e := hi.frame b

  -- Convert the spin-action formula to Riemann components.
  have spin (i j : ι) : w (P.curvatureWithin A s x ![e i,e j]) a =
      (4 : ℝ)⁻¹ • ∑ k, ∑ l,
        θ.metric x (θ.metric.curvatureWithin s x (e i) (e j) (e k)) (e l) •
          ς (b k) (σ (b l) a) := by
    rw [hw]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
    have h (i : ι) : θ x (e i) = b i := hi.self_apply_inverse _
    rw [← hi.map, ← curvature_eq hx hs ho hP hθ hA hlc, h, h, Gram.std_apply]

  rw [curvatureTerm_apply b]
  dsimp only [e] at spin
  simp only [pull_pair, spin, map_smul, map_sum, ← Finset.smul_sum]
  rw [cliff_curvature (rw_metric ho hθ) hx hs hc hc' b he a]
  module

end Yamabe.Dirac

end
end
end OAI
