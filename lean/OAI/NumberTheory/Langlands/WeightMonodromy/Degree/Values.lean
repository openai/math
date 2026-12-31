module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Weight
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Individual eigenvalues
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

/-- Set of eigenvalues. -/
def values (X : FRep k G) (g : G) : Set k := {x | x ∈ X.roots g}

variable {g : G} {x : k}

/-- A permutation realized geometrically. -/
def Realize (e : Equiv.Perm (values X g)) : Prop :=
  ∃ h : G, ∀ x : values X g, ∀ v : X, X.ρ g v = x.val • v →
    X.ρ g (X.ρ h v) = (e x).val • X.ρ h v

theorem realize_one : Realize (1 : Equiv.Perm (values X g)) :=
  ⟨1, fun x v hv => by simpa⟩

instance : Finite (values X g) := by
  classical
  rw [show values X g = ↑(X.roots g).toFinset by ext; simp [values]]
  infer_instance

theorem card_values_le : Nat.card (values X g) ≤ X.dim := by
  classical
  rw [show values X g = ↑(X.roots g).toFinset by ext; simp [values]]
  simp only [Nat.card_eq_fintype_card, Finset.coe_sort_coe, Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
    (X.natDegree_charpoly g))

theorem mem_values : x ∈ values X g ↔ ∃ v : X, v ≠ 0 ∧ X.ρ g v = x • v := by
  change x ∈ (X.ρ g).charpoly.roots ↔ _
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  change End.eigenspace (X.ρ g) x ≠ ⊥ ↔ _
  rw [Submodule.ne_bot_iff]
  exact exists_congr fun _ => (and_congr_left' End.mem_eigenspace_iff).trans and_comm

theorem mem_of_weight (p : χ ∈ weights X a) (i : I) : χ i ∈ values X (a i) := by
  obtain ⟨v,hv,e⟩ := p
  exact mem_values.mpr ⟨v,hv,e i⟩

theorem Split.values_eq (h : Split X a) (i : I) :
    values X (a i) = (fun w => w i) '' weights X a := by
  obtain ⟨_,b,w,h,_⟩ := h
  refine Set.Subset.antisymm ?_ (Set.image_subset_iff.mpr fun _ p => mem_of_weight p i)
  intro x hx
  obtain ⟨v,hv,e⟩ := mem_values.mp hx
  obtain ⟨j,hj⟩ := exists_coord b hv
  exact ⟨_,h.mem j,h.ident hj e⟩
