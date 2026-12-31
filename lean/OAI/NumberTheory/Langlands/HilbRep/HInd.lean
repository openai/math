module

public import OAI.NumberTheory.Langlands.Multiplicity
public import OAI.NumberTheory.Langlands.FRep.Frobenius
import OAI.NumberTheory.Langlands.FRep.Continuity

/-!
# Normalized Hilbert induction through finite index open embeddings

The model `IndModel` needs no particular presentation: just an equivariant linear
equivalence to induced functions, with the mean metric. Existence from FRep induction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open RepresentationTheory.Langlands

open Function Module FRep Topology
open scoped InnerProductSpace ComplexConjugate

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (E : HilbRep H) [FiniteDimensional ℂ E]
  (f : H →* G) [f.range.FiniteIndex]

structure IndModel (J : HilbRep G) [FiniteDimensional ℂ J] where
  equiv : J.flowRep.Equiv (E.flowRep.ind f)
  s : CosetSection f
  mean_inner : ∀ [Fintype (G ⧸ f.range)] (x y : J),
    ⟪x, y⟫_ℂ = (Fintype.card (G ⧸ f.range) : ℂ)⁻¹ *
      ∑ i, ⟪(E.flowRep.indCoords f s (equiv x) i : E),
            (E.flowRep.indCoords f s (equiv y) i : E)⟫_ℂ

section

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype ι]
    (p : V →ₗ[ℂ] (ι → W))

private def metric (x y : V) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, ⟪p x i, p y i⟫_ℂ

private lemma metric_re (x : V) :
    RCLike.re (metric p x x) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖p x i‖^2 := by
  have h : metric p x x = ((((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖p x i‖^2) : ℝ) : ℂ) := by
    unfold metric
    push_cast
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => inner_self_eq_norm_sq_to_K _)
  rw [h]; rfl

@[instance_reducible] private def meanCore [Nonempty ι] (hp : Injective p) : InnerProductSpace.Core ℂ V where
  inner := metric p
  conj_inner_symm _ _ := by
    simp only [metric, map_mul, map_inv₀, map_natCast, map_sum, inner_conj_symm]
  add_left _ _ _ := by
    simp [metric, inner_add_left, Finset.sum_add_distrib, mul_add]
  smul_left _ _ _ := by
    simp [metric, inner_smul_left, ← Finset.mul_sum, mul_left_comm]
  re_inner_nonneg x := by rw [metric_re]; positivity
  definite x h := by
    have he := metric_re p x
    rw [h, map_zero] at he
    have hz := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
    apply hp
    rw [map_zero]
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hz i (Finset.mem_univ _)
    simpa using this

end

private theorem of_core (X : FRep ℂ G) (hX : X.IsContinuous)
    (q : InnerProductSpace.Core ℂ X) :
    ∃ (J : HilbRep G) (_ : FiniteDimensional ℂ J) (e : J.flowRep.Equiv X),
      ∀ v w : J, ⟪v, w⟫_ℂ = q.inner (e v) (e w) := by
  let : NormedAddCommGroup X := InnerProductSpace.Core.toNormedAddCommGroup (cd := q)
  let : InnerProductSpace ℂ X := InnerProductSpace.ofCore q.toCore
  let ρ : G →* (X →L[ℂ] X) :=
    { toFun := fun g => (X.ρ g).toContinuousLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intros; rw [map_mul]; rfl }
  have hc x : Continuous (fun g => ρ g x) := by
    change Continuous (fun g => X.ρ g x)
    let b := finBasis ℂ X
    have he : (fun g => X.ρ g x) = fun g => ∑ i, b.coord i (X.ρ g x) • b i :=
      funext fun _ => (b.sum_repr _).symm
    rw [he]
    exact continuous_finsetSum _ (fun i _ => (hX _ _).smul continuous_const)
  let J : HilbRep G :=
    { V := X
      complete := FiniteDimensional.complete ℂ X
      ρ := ρ
      continuous_ρ := hc }
  exact ⟨J, inferInstanceAs (FiniteDimensional ℂ X),
    Representation.Equiv.refl X.ρ, fun _ _ => rfl⟩

theorem indModel_exists [IsTopologicalGroup G] (hf : IsOpenEmbedding f) :
    ∃ (J : HilbRep G) (_ : FiniteDimensional ℂ J), Nonempty (IndModel E f J) := by
  have hc : E.flowRep.IsContinuous := fun x l =>
    (show E →ₗ[ℂ] ℂ from l).continuous_of_finiteDimensional.comp (E.continuous_ρ x)
  obtain ⟨s, -⟩ := CosetSection.exists_apply_eq (f := f) (1 : G)
  let fi : Fintype (G ⧸ f.range) := Fintype.ofFinite _
  obtain ⟨J, hJ, e, he⟩ := of_core _ (hc.ind hf)
    (meanCore (W := E) _ (E.flowRep.indCoords_injective f s))
  refine ⟨J, hJ, ⟨⟨e, s, ?_⟩⟩⟩
  intro fi'
  obtain rfl : fi = fi' := Subsingleton.elim _ _
  exact he

namespace IndModel

variable {E f} {J : HilbRep G} [FiniteDimensional ℂ J]
    (D : IndModel E f J)

def ev (g : G) : J →ₗ[ℂ] E :=
  (E.flowRep.indEval f g).comp D.equiv.toLinearMap

lemma ev_mul (h : H) (g : G) (x) :
    D.ev (f h * g) x = E.ρ h (D.ev g x) :=
  E.flowRep.indEval_mul f h g (D.equiv x)

lemma ev_ρ (g z) (x) : D.ev g (J.ρ z x) = D.ev (g*z) x := by
  exact (congrArg (E.flowRep.indEval f g)
    (LinearMap.congr_fun (D.equiv.isIntertwining' z) x)).trans
    (E.flowRep.indEval_ρ f g z (D.equiv x))

def coord : J →ₗ[ℂ] ((G ⧸ f.range) → E) :=
  (E.flowRep.indCoords f D.s).comp D.equiv.toLinearMap

lemma coord_apply (x i) :
    D.coord x i = D.ev (D.s i)⁻¹ x :=
  E.flowRep.indCoords_apply ..

lemma mean [Fintype (G ⧸ f.range)] (x y) :
    ⟪x, y⟫_ℂ = (Fintype.card (G ⧸ f.range) : ℂ)⁻¹ *
      ∑ i, ⟪D.ev (D.s i)⁻¹ x, D.ev (D.s i)⁻¹ y⟫_ℂ := by
  simp only [← coord_apply]
  exact D.mean_inner x y

lemma coord_action (x i g) :
    D.coord (J.ρ g x) (g • i) = E.ρ (D.s.cocycle g i) (D.coord x i) :=
  (congrArg (fun v => E.flowRep.indCoords f D.s v (g • i))
    (LinearMap.congr_fun (D.equiv.isIntertwining' g) x)).trans
    (E.flowRep.indCoords_ρ f D.s (D.equiv x) i g)

include D in
theorem unitary (hu : E.Unitary) : J.Unitary := by
  let : Fintype (G ⧸ f.range) := Fintype.ofFinite _
  have h (x : J) : ‖x‖ = Real.sqrt ((Fintype.card (G ⧸ f.range) : ℝ)⁻¹ *
      ∑ i, ‖D.coord x i‖^2) := by
    rw [← metric_re, norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    have hm : ⟪x, x⟫_ℂ = metric D.coord x x := D.mean_inner ..
    rw [hm]
  intro g x
  rw [h, h, ← Equiv.sum_comp (MulAction.toPerm g)]
  unfold Unitary at hu
  simp only [MulAction.toPerm_apply, coord_action, hu]

variable (hf : Injective f)

def delta : E →ₗ[ℂ] J :=
  D.equiv.symm.toLinearMap.comp (E.flowRep.indUnit hf).toLinearMap

lemma delta_ρ (h x) :
    D.delta hf (E.ρ h x) = J.ρ (f h) (D.delta hf x) :=
  (congrArg D.equiv.symm (LinearMap.congr_fun ((E.flowRep.indUnit hf).isIntertwining' h) x)).trans
    (LinearMap.congr_fun (D.equiv.symm.isIntertwining' (f h)) _)

lemma ev_delta_one (x) : D.ev 1 (D.delta hf x) = x := by
  change E.flowRep.indEval f 1 (D.equiv (D.equiv.symm _)) = x
  rw [D.equiv.apply_symm_apply]
  exact E.flowRep.indEval_unit_one hf x

lemma ev_delta_zero {g} (hg : g ∉ f.range) (x) : D.ev g (D.delta hf x) = 0 := by
  change E.flowRep.indEval f g (D.equiv (D.equiv.symm _)) = 0
  rw [D.equiv.apply_symm_apply]
  exact E.flowRep.indEval_unit_of_notMem hf hg x

end IndModel

end OAI.NumberTheory.Langlands.HilbRep
