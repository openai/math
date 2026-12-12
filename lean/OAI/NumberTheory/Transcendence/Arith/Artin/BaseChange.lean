module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Defs

/-! Scalar extension and permutation actions as Artin representations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin
open TensorProduct Filter Topology

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin k G)

section

variable (L : Type) [Field L] [Algebra k L]

/-- Extend scalars to L. -/
@[implicit_reducible] def baseChange : Artin L G where
  V := L ⊗[k] A.V
  ρ :=
    { toFun := fun g => LinearMap.baseChange L (A.ρ g)
      map_one' := by rw [map_one, LinearMap.baseChange_one]
      map_mul' := fun g h => by rw [map_mul, LinearMap.baseChange_mul] }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change LinearMap.baseChange L (A.ρ g) = 1
    rw [hg, LinearMap.baseChange_one]

lemma baseChange_ρ (g : G) :
    (A.baseChange L).ρ g = LinearMap.baseChange L (A.ρ g) := rfl

@[simp] lemma dim_baseChange : (A.baseChange L).dim = A.dim :=
  Module.finrank_baseChange

@[simp] lemma character_baseChange (g : G) :
    (A.baseChange L).character g = algebraMap k L (A.character g) :=
  LinearMap.trace_baseChange _ _

end

@[implicit_reducible] def onSubmodule (W : Submodule k A.V)
    (hW : ∀ g, W ≤ W.comap (A.ρ g)) : Artin k G where
  V := W
  ρ := A.ρ.subrepresentation W hW
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change _ = (1 : Module.End k W)
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = x.val
    rw [hg]; rfl

variable (k) {X : Type} (σ : G →* Equiv.Perm X) (hσ : IsOpen (σ.ker : Set G))

section
variable [Finite X]

/-- Functions on a finite G-set. -/
@[implicit_reducible] def permFun (ho : IsOpen (σ.ker : Set G)) : Artin k G where
  V := X → k
  ρ :=
    { toFun := fun g => {
        toFun := fun x i => x ((σ g)⁻¹ i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul, mul_inv_rev]; rfl }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [ho.mem_nhds σ.ker.one_mem] with g hg
    change σ g = 1 at hg
    change _ = (1 : Module.End k (X → k))
    refine LinearMap.ext fun x => funext fun i => ?_
    change x ((σ g)⁻¹ i) = _
    rw [hg]; rfl

lemma permFun_apply (g : G) (x : X → k) (i : X) :
    (permFun k σ hσ).ρ g x i = x ((σ g)⁻¹ i) := rfl

lemma character_permFun (g : G) :
    (permFun k σ hσ).character g = Nat.card {i // σ g i = i} := by
  classical
  let := Fintype.ofFinite X
  change LinearMap.trace k (X → k) _ = _
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun k X), Matrix.trace,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp
  change ∑ x, (Pi.single x 1 : X → k) ((σ g)⁻¹ x) = _
  have h (x : X) : (σ g)⁻¹ x = x ↔ σ g x = x := Equiv.Perm.inv_eq_iff_eq.trans eq_comm
  simp only [Pi.single_apply, h, Finset.sum_ite]
  simp

end

variable [Fintype X]

def sumFunction (X : Type) [Fintype X] : (X → k) →ₗ[k] k where
  toFun x := ∑ i, x i
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

/-- Augmentation representation on zero-sum functions. -/
@[implicit_reducible] def augmentation (ho : IsOpen (σ.ker : Set G)) : Artin k G :=
  (permFun k σ ho).onSubmodule (sumFunction k X).ker <| by
    intro g x hx
    exact (Equiv.sum_comp (σ g)⁻¹ (x : X → k)).trans hx

lemma augmentation_apply (g : G) (x : (augmentation k σ hσ).V) (i : X) :
    ((augmentation k σ hσ).ρ g x).val i = x.val ((σ g)⁻¹ i) := rfl

end OAI.NumberTheory.Transcendence.Artin
