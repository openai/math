module

public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.HaarPi

/-!
# External product of induction data
-/

@[expose] public section

open Topology MeasureTheory

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec

open MeasureTheory.Langlands

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
  (K : ∀ i, Subgroup (G i))

/-- Product subgroup, with pointwise membership. -/
def subgroupPi : Subgroup (∀ i, G i) where
  carrier := {x | ∀ i, x i ∈ K i}
  one_mem' i := (K i).one_mem
  mul_mem' hx hy i := (K i).mul_mem (hx i) (hy i)
  inv_mem' hx i := (K i).inv_mem (hx i)

variable {M P : ι → Type} [∀ i, Group (M i)] [∀ i, Group (P i)] [Fintype ι]
  (s : ∀ i, IndSpec (G i) (P i) (M i))

/-- Product induction, e.g. induction on the blocks of a Levi. -/
def pi : IndSpec (∀ i, G i) (∀ i, P i) (∀ i, M i) where
  emb := MonoidHom.piMap (fun i => (s i).emb)
  proj := MonoidHom.piMap (fun i => (s i).proj)
  K := subgroupPi (fun i => (s i).K)
  half := {
    toFun x := ∏ i, (s i).half (x i)
    map_one' := by simp
    map_mul' x y := by simp [Finset.prod_mul_distrib] }

lemma pi_half (p) : (pi s).half p = ∏ i, (s i).half (p i) := rfl
lemma pi_emb (p) (i) : (pi s).emb p i = (s i).emb (p i) := rfl
lemma pi_proj (p) (i) : (pi s).proj p i = (s i).proj (p i) := rfl

variable [∀ i, TopologicalSpace (G i)]

/-- Identify subgroup of product with product. -/
def subgroupEquiv : (∀ i, K i) ≃ₜ subgroupPi K where
  toFun x := ⟨fun i => x i, fun i => (x i).property⟩
  invFun y i := ⟨y.val i, y.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi (fun i =>
    continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
  continuous_invFun := continuous_pi (fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _)

abbrev kPi : (∀ i, (s i).K) ≃ₜ (pi s).K := subgroupEquiv _


section
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, SecondCountableTopology (G i)]

lemma subgroup_integral [∀ i, CompactSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)]
    {J : Subgroup (∀ i, G i)}
    [CompactSpace J] [MeasurableSpace J]
    [BorelSpace J]
    (a : (∀ i, K i) ≃ₜ J) (ha : a 1 = 1) (hm : ∀ x y, a (x * y) = a x * a y)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : J → E) :
    (∫ k, f k ∂haarProb J) =
      ∫ x, f (a x) ∂Measure.pi (fun i => haarProb (K i)) := by
  have : ∀ i, SecondCountableTopology (K i) :=
    fun _ => IsEmbedding.subtypeVal.secondCountableTopology
  rw [eq_haarProb (Measure.pi _)]
  let e : (∀ i, K i) →ₜ* J :=
    { toFun := a
      continuous_toFun := a.continuous
      map_one' := ha
      map_mul' := hm }
  exact ((haarProb_preserving e a.surjective).integral_comp
    a.measurableEmbedding f).symm

omit [∀ i, IsTopologicalGroup (G i)] [∀ i, SecondCountableTopology (G i)] in
lemma compact_pi [∀ i, CompactSpace (s i).K] : CompactSpace (pi s).K :=
  (kPi s).compactSpace

lemma kMean_pi [∀ i, CompactSpace (s i).K] [∀ i, MeasurableSpace (s i).K]
    [∀ i, BorelSpace (s i).K] (f : (∀ i, G i) → ℂ) :
    (pi s).kMean f =
      ∫ x, f (fun i => x i) ∂Measure.pi (fun i => haarProb (s i).K) := by
  let K i := (s i).K
  have hp := compact_pi s
  borelize ((pi s).K : Type)
  rw [kMean_eq]
  exact subgroup_integral K (kPi s) rfl (fun _ _ => rfl) (fun k => f k)

end

variable [∀ i, TopologicalSpace (P i)]

abbrev hPi : (∀ i, (s i).H) ≃ₜ (pi s).H := subgroupEquiv _

variable [∀ i, TopologicalSpace (M i)] {s}

lemma geometry_pi (d : ∀ i, (s i).Geometry) : (pi s).Geometry where
  emb := .piMap (fun i => (d i).emb)
  proj := continuous_pi fun i => (d i).proj.comp (continuous_apply i)
  half := continuous_finsetProd _ fun i _ => (d i).half.comp (continuous_apply i)
  half_pos _ := Finset.prod_pos fun i _ => (d i).half_pos _
  compact := by
    have := fun i => (d i).compact
    exact compact_pi s
  factorization g := by
    choose p k h using fun i => (d i).factorization (g i)
    exact ⟨p, kPi s k, funext h⟩

variable [∀ i, IsMatrixLie (G i)] [∀ i, IsMatrixLie (P i)]

lemma regular_pi (d : ∀ i, (s i).Regular) : (pi s).Regular where
  toGeometry := geometry_pi (fun i => (d i).toGeometry)
  split := by
    choose j hj using fun i => (d i).split
    exact ⟨⟨MonoidHom.piMap (fun i => (j i).toMonoidHom),
      continuous_pi fun i => (j i).continuous.comp (continuous_apply i)⟩,
      fun m => funext fun i => hj i (m i)⟩
  unimodular := by
    have := fun i => (d i).unimodular
    infer_instance
  normalized p := by
    rw [modularCharacter_pi, pi_half, ← Finset.prod_pow, NNReal.coe_prod]
    exact Finset.prod_congr rfl (fun i _ => (d i).normalized _)

end OAI.NumberTheory.Langlands.IndSpec
