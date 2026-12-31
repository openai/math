module

public import OAI.NumberTheory.Langlands.PTensor.Map
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Invariance across dense scalar change and pre-Hilbert embeddings

We need this for rational square decompositions after taking the norm in a real Hilbert
space, including when the rational space was not separated. To prove no norm is lost, we
extend the canonical bilinear map by continuity and orthogonal projection in each input.
Even though the map was initially only bilinear over a dense subfield, the extension is
balanced over the large field by continuity and so still gives the reverse estimate for
the projective norm there.
-/

namespace OAI.NumberTheory.Langlands.PTensor

variable {k K E F : Type*} [NontriviallyNormedField k] [RCLike K] [NormedAlgebra k K]
  [SeminormedAddCommGroup E] [NormedSpace k E]
  [SeminormedAddCommGroup F] [NormedSpace k F]

section Extension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace K H] [CompleteSpace H]
  [NormedSpace k H] [IsScalarTower k K H]

private lemma exists_extension (hd : DenseRange (algebraMap k K))
    {X : Type*} [SeminormedAddCommGroup X] [T0Space X] [NormedSpace k X] [CompleteSpace X]
    {f : E →L[k] H} (hf : Isometry f) {b : E →L[k] X} (hb : ‖b‖ ≤ 1) :
    ∃ g : H →L[k] X, ‖g‖ ≤ 1 ∧ ∀ x, g (f x) = b x := by
  let V := f.range.topologicalClosure
  have hV : IsClosed (V : Set H) := isClosed_closure
  let W : Submodule K H :=
    { V with
      smul_mem' := by
        intro r x hx
        refine hd.induction_on r (hV.preimage (continuous_id.smul continuous_const)) ?_
        intro c
        rw [IsScalarTower.algebraMap_smul]
        exact V.smul_mem _ hx }
  have : CompleteSpace W := hV.completeSpace_coe
  let p := W.orthogonalProjectionOnto.restrictScalars k
  let i := p.comp f
  have hi (x) : (i x : H) = f x := by
    have hx : f x ∈ W := subset_closure ⟨x, rfl⟩
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨f x, hx⟩ : W))
  have hdi : DenseRange i := by
    intro x
    refine closure_subtype.mpr (closure_mono (s := Set.range f) ?_ x.property)
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, hi y⟩
  have hiNorm (x) : ‖i x‖ = ‖x‖ := by
    change ‖(i x : H)‖ = _
    rw [hi, hf.norm_map_of_map_zero (map_zero f)]
  have hiIso := AddMonoidHomClass.isometry_of_norm i hiNorm
  let g := b.extend i
  have he (x) : g (i x) = b x := b.extend_eq hdi hiIso.isUniformInducing x
  have hg : ‖g‖ ≤ 1 := by
    refine g.opNorm_le_bound zero_le_one fun y => hdi.induction_on y ?_ ?_
    · exact isClosed_le g.continuous.norm (continuous_const.mul continuous_norm)
    · intro x; rw [he, hiNorm]; exact b.le_of_opNorm_le hb _
  have hp : ‖p‖ ≤ 1 := W.orthogonalProjectionOnto_norm_le
  exact ⟨g.comp p, (g.opNorm_comp_le p).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans hp), he⟩

end Extension

open scoped TensorProduct

private lemma exists_addLift (hd : DenseRange (algebraMap k K))
    [NormedSpace K E] [NormedSpace K F] [IsScalarTower k K E] [IsScalarTower k K F]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace k X]
    {b : E →L[k] F →L[k] X} (hb : ‖b‖ ≤ 1) :
    ∃ g : (E ⊗[K] F) →+ X, (∀ x y, g (x ⊗ₜ[K] y) = b x y) ∧
      ∀ t, ‖g t‖ ≤ ‖ofTensor t‖ := by
  let a : E →+ F →+ X := {
    toFun := fun x => (b x).toLinearMap.toAddMonoidHom
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  have hbal : ∀ (r : K) (x : E) (y : F), a (r • x) y = a x (r • y) := by
    intro r x y
    change b (r • x) y = b x (r • y)
    refine hd.induction_on r (isClosed_eq ?_ ?_) ?_
    · fun_prop
    · fun_prop
    · simp
  let g := TensorProduct.liftAddHom a hbal
  have hg (x y) : g (x ⊗ₜ[K] y) = b x y := TensorProduct.liftAddHom_tmul a hbal x y
  refine ⟨g, hg, fun t => ?_⟩
  rw [norm_ofTensor]
  apply le_csInf (costs_nonempty t)
  rintro _ ⟨n, x, y, rfl, rfl⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hg]
  simpa using (b (x i)).le_of_opNorm_le (b.le_of_opNorm_le hb _) (y i)

variable {σ : k →+* K} [RingHomIsometric σ]

private lemma lower (hd : DenseRange (algebraMap k K)) (hσ : σ = algebraMap k K)
    {G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace K G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace K H] [CompleteSpace H]
    [NormedSpace k G] [NormedSpace k H] [IsScalarTower k K G] [IsScalarTower k K H]
    {f : E →SL[σ] G} {g : F →SL[σ] H} (hf : Isometry f) (hg : Isometry g)
    (t : E ⊗π[k] F) : ‖t‖ ≤ ‖map f g t‖ := by
  let f' : E →L[k] G := { f with
    map_smul' := fun c x => by
      change f _ = c • f _
      rw [map_smulₛₗ]
      simp only [show σ c = algebraMap k K c from DFunLike.congr_fun hσ c, IsScalarTower.algebraMap_smul] }
  let g' : F →L[k] H := { g with
    map_smul' := fun c y => by
      change g _ = c • g _
      rw [map_smulₛₗ]
      simp only [show σ c = algebraMap k K c from DFunLike.congr_fun hσ c, IsScalarTower.algebraMap_smul] }
  obtain ⟨a, ha, ha'⟩ := exists_extension hd (f := f') hf (b := tmul k (F := F)) (norm_tmul_le_one k E F)
  obtain ⟨b, hb, hb'⟩ := exists_extension hd (f := g') hg (b := a.flip)
    (by rw [ContinuousLinearMap.opNorm_flip]; exact ha)

  obtain ⟨u, hu, hu'⟩ := exists_addLift hd (b := b.flip)
    (by rw [ContinuousLinearMap.opNorm_flip]; exact hb)
  refine (denseRange_ofTensor _ _ _).induction_on t
    (isClosed_le continuous_norm (map f g).continuous.norm) ?_
  intro s
  rw [map_ofTensor]
  have h : u (TensorProduct.map f.toLinearMap g.toLinearMap s) = ofTensor s := by
    induction s with
    | tmul x y =>
      rw [TensorProduct.map_tmul, hu, ofTensor_tmul]
      change b (g' y) (f' x) = _
      rw [hb', ContinuousLinearMap.flip_apply, ha']
    | add s v hs hv => rw [map_add, map_add, hs, hv, map_add]
  rw [← h]
  exact hu' _

open UniformSpace

omit [NormedAlgebra k K] in
private lemma upper {G H : Type*}
    [SeminormedAddCommGroup G] [NormedSpace K G]
    [SeminormedAddCommGroup H] [NormedSpace K H]
    {f : E →SL[σ] G} {g : F →SL[σ] H} (hf : Isometry f) (hg : Isometry g)
    (t : E ⊗π[k] F) : ‖map f g t‖ ≤ ‖t‖ := by
  have hf' : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun x => by
    simpa using (hf.dist_eq x 0).le
  have hg' : ‖g‖ ≤ 1 := g.opNorm_le_bound zero_le_one fun x => by
    simpa using (hg.dist_eq x 0).le
  simpa using (map f g).le_of_opNorm_le
    ((norm_map_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf').trans hg')) t

private lemma iso (hd : DenseRange (algebraMap k K)) (hσ : σ = algebraMap k K)
    {G H : Type*} [SeminormedAddCommGroup G] [InnerProductSpace K G]
    [SeminormedAddCommGroup H] [InnerProductSpace K H]
    [NormedSpace k G] [NormedSpace k H] [IsScalarTower k K G] [IsScalarTower k K H]
    {f : E →SL[σ] G} {g : F →SL[σ] H} (hf : Isometry f) (hg : Isometry g) :
    Isometry (map f g) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun t => le_antisymm (upper hf hg t) ?_
  let i : G →L[K] Completion G := Completion.toComplL
  let j : H →L[K] Completion H := Completion.toComplL
  have hi : Isometry i := Completion.toComplₗᵢ.isometry
  have hj : Isometry j := Completion.toComplₗᵢ.isometry
  calc
    _ ≤ ‖map (i.comp f) (j.comp g) t‖ :=
      lower hd hσ (hi.comp hf) (hj.comp hg) t
    _ = ‖map i j (map f g t)‖ := by rw [map_comp]; rfl
    _ ≤ _ := upper hi hj _


public lemma isometry_map {A B G H : Type*}
    [SeminormedAddCommGroup A] [NormedSpace K A]
    [SeminormedAddCommGroup B] [NormedSpace K B]
    [SeminormedAddCommGroup G] [InnerProductSpace K G]
    [SeminormedAddCommGroup H] [InnerProductSpace K H]
    {f : A →L[K] G} {g : B →L[K] H} (hf : Isometry f) (hg : Isometry g) :
    Isometry (map f g) :=
  iso (σ := RingHom.id K) denseRange_id rfl hf hg

public instance : RingHomIsometric (algebraMap ℚ ℝ) :=
  ⟨fun {_} => by rw [norm_algebraMap, norm_one, mul_one]⟩

public lemma isometry_map_rat {A B G H : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℚ A]
    [SeminormedAddCommGroup B] [NormedSpace ℚ B]
    [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : A →SL[algebraMap ℚ ℝ] G} {g : B →SL[algebraMap ℚ ℝ] H}
    (hf : Isometry f) (hg : Isometry g) :
    Isometry (map f g) := by
  let := NormedSpace.restrictScalars ℚ ℝ G
  let := NormedSpace.restrictScalars ℚ ℝ H
  exact iso Rat.denseRange_cast rfl hf hg

end OAI.NumberTheory.Langlands.PTensor
