module

public import OAI.NumberTheory.Langlands.SU2Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Torus and normal subgroups of SU(2)

Half trace classifies conjugacy and the only proper nontrivial normal
subgroup is the center.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.SU2
open scoped Quaternion
open Function

/-- The standard torus, oriented so `Circle.exp θ` goes to the quaternion
cos θ + i sin θ. -/
def torus : Circle →ₜ* SU2 where
  toFun z := ⟨Quaternion.ofComplex z, of_normSq (by
    rw [Quaternion.normSq_def', Quaternion.coe_ofComplex]
    simpa [Complex.normSq_apply, sq] using z.normSq_coe)⟩
  map_one' := ext (map_one Quaternion.ofComplex)
  map_mul' z w := ext (map_mul Quaternion.ofComplex (z : ℂ) w)
  continuous_toFun := by
    apply isEmbedding_coe.continuous_iff.2
    exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_subtype_val

@[simp] lemma coe_torus (z : Circle) : ((torus z : SU2) : ℍ) = ↑(z : ℂ) := rfl

@[simp] lemma re_torus (z : Circle) : (torus z).re = (z : ℂ).re := rfl

lemma torus_injective : Injective torus := fun _ _ h =>
  Circle.ext (Quaternion.ofComplex.injective (congrArg ((↑) : SU2 → ℍ) h))

@[simp] lemma torus_neg (z : Circle) : torus (-z) = -torus z :=
  ext (map_neg Quaternion.ofComplex (z : ℂ))

lemma re_torus_exp (θ : ℝ) : (torus (Circle.exp θ)).re = Real.cos θ := by
  simp [Circle.coe_exp]

def i : SU2 := ⟨⟨0, 1, 0, 0⟩, of_normSq (by simp [Quaternion.normSq_def'])⟩

def j : SU2 := ⟨⟨0, 0, 1, 0⟩, of_normSq (by simp [Quaternion.normSq_def'])⟩

lemma coe_i : (i : ℍ) = ⟨0, 1, 0, 0⟩ := rfl

lemma coe_j : (j : ℍ) = ⟨0, 0, 1, 0⟩ := rfl

@[simp] lemma re_i : i.re = 0 := rfl
@[simp] lemma re_j : j.re = 0 := rfl

lemma j_mul_torus (z : Circle) : j * torus z = (torus z)⁻¹ * j := by
  apply ext
  rw [coe_mul, coe_mul, coe_inv_eq_star]
  ext <;> simp [coe_j]

variable {u v : SU2}

lemma add_inv (u : SU2) : (u : ℍ) + ↑(u⁻¹ : SU2) = ↑(2 * u.re) := by
  rw [coe_inv_eq_star, Quaternion.self_add_star']
  rfl

private lemma isConj_of_ne (h : u.re = v.re) (hne : u⁻¹ ≠ v) : IsConj u v := by
  let x := (v : ℍ) - ↑(u⁻¹ : SU2)
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mt coe_inj.mp hne.symm))
  let a : SU2 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
  refine isConj_iff.mpr ⟨a, mul_inv_eq_iff_eq_mul.mpr (ext ?_)⟩
  change (‖x‖⁻¹ • x) * ↑u = (v : ℍ) * (‖x‖⁻¹ • x)
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have hx' : x = (u : ℍ) - ↑(v⁻¹ : SU2) := by
    rw [show x = _ from rfl, sub_eq_sub_iff_add_eq_add, add_inv, add_inv, h]
  conv_rhs => rw [hx']
  simp only [x, sub_mul, mul_sub, ← coe_mul, inv_mul_cancel, mul_inv_cancel]

lemma torus_isConj (z : Circle) (h : (z : ℂ).re = u.re) : IsConj (torus z) u := by
  obtain rfl | hne := eq_or_ne (torus z)⁻¹ u
  · exact isConj_iff.mpr ⟨j, mul_inv_eq_iff_eq_mul.mpr (j_mul_torus _)⟩
  · exact isConj_of_ne h hne

lemma arccos_isConj (u : SU2) : IsConj (torus (Circle.exp (Real.arccos u.re))) u := by
  apply torus_isConj
  rw [← re_torus, re_torus_exp, Real.cos_arccos u.neg_le_re u.re_le]

lemma exists_torus (u : SU2) : ∃ z : Circle, IsConj (torus z) u :=
  ⟨_, u.arccos_isConj⟩

lemma isConj_iff_re : IsConj u v ↔ u.re = v.re := by
  constructor
  · rintro h
    obtain ⟨a, rfl⟩ := isConj_iff.mp h
    exact (re_conj ..).symm
  · intro h
    apply (arccos_isConj u).symm.trans
    rw [h]
    exact arccos_isConj v

lemma isConj_inv (u : SU2) : IsConj u u⁻¹ := isConj_iff_re.mpr (re_inv u).symm

lemma exists_path (u : SU2) : Joined 1 u := by
  obtain ⟨a, ha⟩ := isConj_iff.mp (arccos_isConj u)
  exact ⟨{
    toFun := fun t => a * torus (Circle.exp ((t : ℝ) * Real.arccos u.re)) * a⁻¹
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simpa using ha
  }⟩

instance : PathConnectedSpace SU2 :=
  ⟨inferInstance, fun u v => u.exists_path.symm.trans v.exists_path⟩

lemma exists_square (u : SU2) : ∃ v : SU2, v ^ 2 = u := by
  obtain ⟨a, ha⟩ := isConj_iff.mp (arccos_isConj u)
  use a * torus (Circle.exp (Real.arccos u.re / 2)) * a⁻¹
  rw [conj_pow, sq, ← map_mul, ← Circle.exp_add, add_halves, ha]

open scoped commutatorElement

lemma exists_commutator (u : SU2) : ∃ a b : SU2, ⁅a, b⁆ = u := by
  obtain ⟨v, rfl⟩ := u.exists_square
  obtain ⟨a, ha⟩ := isConj_iff.mp v.isConj_inv.symm
  exact ⟨a, v⁻¹, by rw [commutatorElement_def, ha, inv_inv, sq]⟩

instance : Group.IsPerfect SU2 where
  commutator_eq_top := by
    refine top_unique (fun u _ => ?_)
    obtain ⟨a, b, rfl⟩ := u.exists_commutator
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-! ## Center and normals -/

lemma self_inverse (hu : u⁻¹ = u) : u = 1 ∨ u = -1 := by
  have h : ((u : ℍ) - 1) * (↑u + 1) = 0 := by
    have h : (u : ℍ) * u = 1 := by rw [← coe_mul, show u * u = 1 by nth_rw 1 [← hu]; simp, coe_one]
    rw [sub_mul, mul_add, h, mul_one, one_mul, add_comm, sub_self]
  obtain h | h := mul_eq_zero.mp h
  · exact .inl (ext (sub_eq_zero.mp h))
  · exact .inr (ext (eq_neg_of_add_eq_zero_left h))

lemma mem_center_iff : u ∈ Subgroup.center SU2 ↔ u = 1 ∨ u = -1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := isConj_iff.mp u.isConj_inv
    apply self_inverse
    rw [← ha, h, mul_inv_cancel_right]
  · rintro (rfl | rfl) <;> simp

open Filter Topology

lemma normal_le_center {N : Subgroup SU2} [hN : N.Normal] (hne : N ≠ ⊤) :
    N ≤ Subgroup.center SU2 := by
  intro u hu
  rw [Subgroup.mem_center_iff]
  intro a
  by_contra hne'
  -- Traces of commutators cover an interval ending at 1.
  let f (b : SU2) := b * u * b⁻¹ * u⁻¹
  have hf : Continuous (re ∘ f) := by unfold f; fun_prop
  have hfa : (f a).re < 1 :=
    lt_of_le_of_ne (re_le _) (by simpa [f, mul_inv_eq_iff_eq_mul] using hne')
  have hmem : (N : Set SU2) ∈ 𝓝 (1 : SU2) := by
    have h : ∀ᶠ v in 𝓝 (1 : SU2), (f a).re < v.re :=
      continuous_re.continuousAt.eventually (lt_mem_nhds (by simpa using hfa))
    refine h.mono ?_
    intro v hv
    obtain ⟨b, hb⟩ := intermediate_value_univ a 1 hf (show v.re ∈ Set.Icc _ _ from
      ⟨hv.le, by simpa [f] using v.re_le⟩)
    obtain ⟨c, rfl⟩ := isConj_iff.mp (isConj_iff_re.mpr hb)
    exact hN.conj_mem _ (N.mul_mem (hN.conj_mem u hu b) (N.inv_mem hu)) c
  have hop := N.isOpen_of_mem_nhds hmem
  have hc : IsClopen (N : Set SU2) := ⟨N.isClosed_of_isOpen hop, hop⟩
  exact hne (SetLike.coe_injective (hc.eq_univ ⟨1, N.one_mem⟩))

lemma normal_trichotomy (N : Subgroup SU2) [N.Normal] :
    N = ⊥ ∨ N = Subgroup.center SU2 ∨ N = ⊤ := by
  by_cases htop : N = ⊤
  · exact .inr (.inr htop)
  have hle := normal_le_center htop
  by_cases hneg : -1 ∈ N
  · refine .inr (.inl (le_antisymm hle ?_))
    intro u hu
    rcases mem_center_iff.mp hu with rfl | rfl
    · exact N.one_mem
    · exact hneg
  · left
    apply bot_unique
    intro u hu
    rcases mem_center_iff.mp (hle hu) with rfl | rfl
    · exact one_mem _
    · exact (hneg hu).elim

end OAI.NumberTheory.Langlands.SU2
