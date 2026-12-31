module

public import OAI.NumberTheory.Langlands.LAG.CompactAPI
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.Langlands.LAG.Char

/-!
# Joint monodromy groups (P7 Z:joint)

Let `X` be a tuple of representations of `Γ` over `ℂ`. Define its joint
monodromy group `G` (Zariski closure). For a distinguished line `X d`,
let `G1` be the kernel of its character `ν`. A tuple of integer weights `w`
defines a central cocharacter `lam` of the ambient product of general
linear groups. Later we exhibit hypotheses under which it lands in `G`
and `G1` has a compact form. Then we'll apply this to pure Galois
representations with `X d` cyclotomic.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open LAG

variable {Γ : Type} [Group Γ] {I : Type} (X : I → FRep ℂ Γ) (w : I → ℤ) (d : I)

/-- Product of the general linear groups. -/
abbrev Ambient := ∀ i, (Module.End ℂ (X i))ˣ

namespace EndTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

scoped instance : TopologicalSpace (Module.End ℂ V) := coordTopology ℂ _

scoped instance : IsTopologicalGroup (Module.End ℂ V)ˣ :=
  CompatibleTopology.isTopologicalGroup ℂ _

scoped instance : T2Space (Module.End ℂ V)ˣ :=
  CompatibleTopology.t2Space ℂ _

end EndTopology

open scoped EndTopology

/-- Joint action. -/
def tuple : Γ →* Ambient X := MonoidHom.pi fun i => (X i).ρ.asGroupHom

/-- Joint monodromy group. -/
def G : Subgroup (Ambient X) := zClosureGroup ℂ (tuple X).range

/-- Joint action into the joint monodromy group. -/
def rep : Γ →* G X := zClosureRestrict ℂ (tuple X)

theorem zDense : ZDense ℂ (Set.range (rep X)) := zDense_range_zClosureRestrict _

/-- Tautological action of the joint monodromy group on the block indexed by `i`. -/
@[implicit_reducible]
def block (i : I) : FRep ℂ (G X) :=
  (FRep.taut ..).comp ((Pi.evalMonoidHom _ i).comp (G X).subtype)

theorem block_ρ (i : I) (g : G X) : (block X i).ρ g = (g.val i).val := rfl

theorem block_comp (i : I) : (block X i).comp (rep X) = X i := rfl

theorem block_algebraic (i : I) : (block X i).Algebraic :=
  (FRep.algebraic_taut _).comp _ ((regular_subgroup_subtype _).apply i)

/-- Determinant of the distinguished block (which will have dimension 1). -/
def ν : G X →* ℂˣ := (block X d).det.toHomUnits

theorem ν_rep (g : Γ) : (ν X d (rep X g)).val = (X d).det g := rfl

theorem regular_ν : Regular ℂ (ν X d) :=
  (regular_units_hom_iff _).mpr
    ((regular_det ℂ _).comp ((regular_subgroup_subtype _).apply d).units_val)

/-- Kernel of the distinguished character. -/
def G1 : Subgroup (G X) := (ν X d).ker

theorem ν_G1 (h : G1 X d) : ν X d h = 1 := h.property

instance [Finite I] : Affine ℂ (G X) := by unfold G; infer_instance

instance [Finite I] : Affine ℂ (G1 X d) :=
  (zClosed_eq (regular_ν X d) (regular_const (y := 1))).affine

/-- Pure element: semisimple with the expected absolute values. -/
structure PureAt (q : ℝ) (g : Γ) : Prop where
  gt_one : 1 < q
  ss (i : I) : Module.End.IsSemisimple ((X i).ρ g)
  norm (i : I) : ∀ x ∈ (X i).roots g, ‖x‖ = q ^ ((w i : ℝ) / 2)
  det : (X d).det g = q

/-- Cocharacter of the ambient product, with weights `w`. -/
def lam : ℂˣ →* Ambient X :=
  MonoidHom.pi fun i =>
    (Units.map (algebraMap ℂ _).toMonoidHom).comp (zpowGroupHom (w i))

theorem lam_apply (z : ℂˣ) (i : I) :
    (lam X w z i).val = (z ^ w i).val • 1 := rfl

theorem regular_zpow (b : ℤ) : Regular ℂ (fun z : ℂˣ => z ^ b) := by
  induction b using Int.induction_on with
  | zero => simpa using regular_const
  | succ b h =>
    simp only [zpow_add, zpow_one]
    exact h.mul regular_id
  | pred b h =>
    simp only [sub_eq_add_neg, zpow_add, zpow_neg_one]
    exact h.mul regular_id.inv

theorem regular_lam : Regular ℂ (lam X w) := by
  refine regular_pi_iff.mpr fun i => (regular_units_hom_iff
    ((Pi.evalMonoidHom _ i).comp (lam X w))).mpr ?_
  exact (regular_zpow (w i)).units_val.smul (regular_const (y := 1))

theorem lam_commute (z : ℂˣ) (a : Ambient X) : Commute (lam X w z) a :=
  funext fun i => Units.ext (Algebra.commutes (z ^ w i).val _)

/-- The hypotheses giving simple, centered blocks. -/
structure Centered : Prop where
  simple (i : I) : (X i).Simple
  dim : (X d).dim = 1
  weight : w d = 2
  central (z : ℂˣ) : lam X w z ∈ G X

variable {X w d}

/-- Representative of the conjugacy class of the normalized element
in a (typically maximal compact) subgroup. -/
def Represents (w : I → ℤ) (q : ℝ) (g : Γ) {K : Subgroup (G1 X d)} (x : K) : Prop :=
  ∃ h : G1 X d,
    (∀ i, (block X i).ρ h = ((q ^ (-(w i : ℝ) / 2) : ℝ) : ℂ) • (X i).ρ g) ∧
    IsConj h x

namespace Centered

variable (h : Centered X w d)

/-- Central cocharacter. -/
def cochar : ℂˣ →* G X := (lam X w).codRestrict _ h.central

/-- Block-homogeneous representation of degree `b`. -/
def Homogeneous (b : ℤ) (Y : FRep ℂ (G X)) : Prop :=
  ∀ z : ℂˣ, Y.ρ (h.cochar z) = (z ^ b).val • 1

theorem homogeneous_block (i : I) : h.Homogeneous (w i) (block X i) := fun _ => rfl

theorem ν_cochar (z : ℂˣ) : ν X d (h.cochar z) = z ^ 2 := by
  apply Units.ext
  change LinearMap.det ((block X d).ρ _) = _
  rw [h.homogeneous_block d z, h.weight, LinearMap.det_smul, map_one, mul_one,
    show Module.finrank ℂ (block X d) = 1 from h.dim, pow_one]
  rfl

private theorem square (x : ℂˣ) : ∃ z : ℂˣ, z ^ 2 = x := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ 2 = x.val := ⟨_, Complex.cpow_ofNat_inv_pow _ 2⟩
  have h0 : a ≠ 0 := by rintro rfl; exact x.ne_zero (by simp [← ha])
  exact ⟨Units.mk0 a h0, Units.ext ha⟩

theorem factors (g : G X) : ∃ (z : ℂˣ) (a : G1 X d), h.cochar z * a.val = g := by
  obtain ⟨z, hz⟩ := square (ν X d g)
  have he : ν X d ((h.cochar z)⁻¹ * g) = 1 := by rw [map_mul, map_inv, ν_cochar, hz, inv_mul_cancel]
  exact ⟨z, ⟨_, he⟩, mul_inv_cancel_left ..⟩

theorem compSub_surjective {b : ℤ} {Y : FRep ℂ (G X)} (hY : h.Homogeneous b Y) :
    Function.Surjective (Y.compSub (G1 X d).subtype) := by
  refine FRep.compSub_surjective_of_smul fun g => ?_
  obtain ⟨z, a, rfl⟩ := h.factors g
  rw [map_mul, hY, smul_mul_assoc, one_mul]
  exact ⟨a, _, rfl⟩

include h

theorem simple_block (i : I) : (block X i).Simple :=
  FRep.simple_of_comp (f := rep X) (by rw [block_comp]; exact h.simple i)

theorem simple_block_G1 (i : I) : ((block X i).comp (G1 X d).subtype).Simple :=
  ((block X i).simple_comp_iff_of_sub
    (h.compSub_surjective (h.homogeneous_block i))).mpr (h.simple_block i)

variable [Finite I]

theorem embedding : HasSemisimpleEmbedding ℂ (G1 X d) :=
  .of_pi_taut ((G X).subtype.comp (G1 X d).subtype)
    ((CoordEmbedding.subgroup_subtype _).comp (CoordEmbedding.subgroup_subtype _))
    (fun i => (h.simple_block_G1 i).semisimple)

theorem exists_maximal [CompactAPI] : ∃ K : Subgroup (G1 X d), MaximalCompact K :=
  h.embedding.exists_maximal

theorem form [CompactAPI] {K : Subgroup (G1 X d)} (hK : MaximalCompact K) :
    CompactForm K := hK.form h.embedding

end Centered

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
