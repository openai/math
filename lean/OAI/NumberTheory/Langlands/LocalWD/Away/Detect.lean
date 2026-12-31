module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Detecting by additive characters

In an adic representation, if an element sufficiently near the
identity acts nontrivially, it can be detected by an additive
character with values in the prime residue field, defined on some
open subgroup. Used to reduce the tame criterion to Kummer theory.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open Filter Topology IsUltrametricDist

variable {k G : Type} [NormedField k] [IsUltrametricDist k]
  {p : ℕ}
variable [Group G] [TopologicalSpace G]

/-- Invisible by mod p characters of open subgroups. -/
def Invisible (p : ℕ) (g : G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ h : g ∈ H, ∀ f : H → ZMod p,
    (∀ x y, f (x * y) = f x + f y) → (∀ᶠ x in 𝓝 1, f x = 0) → f ⟨g, h⟩ = 0

private theorem separated (p : ℕ) [Fact p.Prime] {A : Type} [AddCommGroup A]
    (ht : ∀ x : A, p • x = 0) (x : A) (h : ∀ f : A →+ ZMod p, f x = 0) : x = 0 := by
  suffices ∀ [Module (ZMod p) A], x = 0 from @this (AddCommGroup.zmodModule ht)
  intro
  exact (Module.forall_dual_apply_eq_zero_iff (ZMod p) x).mp (fun f => h f.toAddMonoidHom)

/-- Approximate characters likewise cannot see g or its inverse. -/
private theorem Invisible.approx {g : G} [Fact p.Prime] (hg : Invisible p g)
    (hp : ‖(p : k)‖ < 1) {H : Subgroup G} (hH : IsOpen (H : Set G)) (h : g ∈ H)
    {r : ℝ} (hr : 0 < r) (f : H → k) (hf : ∀ x, ‖f x‖ ≤ r)
    (ha : ∀ x y, ‖f (x * y) - (f x + f y)‖ < r) (hs : ∀ᶠ x in 𝓝 1, ‖f x‖ < r) :
    ‖f ⟨g, h⟩‖ < r ∧ ‖f ((⟨g, h⟩ : H)⁻¹)‖ < r := by
  let B : AddSubgroup k := {
    carrier := {x | ‖x‖ ≤ r}
    zero_mem' := (norm_zero.trans_le hr.le)
    add_mem' := fun h₁ h₂ => (norm_add_le_max _ _).trans (max_le h₁ h₂)
    neg_mem' := fun hx => (norm_neg _).trans_le hx }
  let B₀ : AddSubgroup B := {
    carrier := {x | ‖(x : k)‖ < r}
    zero_mem' := (norm_zero.trans_lt hr)
    add_mem' := fun h₁ h₂ => (norm_add_le_max _ _).trans_lt (max_lt h₁ h₂)
    neg_mem' := fun hx => (norm_neg _).trans_lt hx }
  let q := QuotientAddGroup.mk' B₀
  have hv (x) : q x = 0 ↔ ‖(x : k)‖ < r := QuotientAddGroup.eq_zero_iff x
  have htor (x : B ⧸ B₀) : p • x = 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective B₀ x
    change p • q y = 0
    rw [← map_nsmul, hv]
    change ‖p • (y : k)‖ < r
    rw [nsmul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (show ‖(y : k)‖ ≤ r from y.property) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hp hr).trans_eq (one_mul _))
  let F (x : H) : B := ⟨f x, hf x⟩
  have hq (x y : H) : q (F (x * y)) = q (F x) + q (F y) := by
    rw [← map_add, ← sub_eq_zero, ← map_sub, hv]
    exact ha x y
  let u : H := ⟨g, h⟩
  have hu : q (F u) = 0 := by
    apply separated p htor
    intro ℓ
    refine hg H hH h (fun x => ℓ (q (F x))) ?_ ?_
    · intro x y
      rw [hq, map_add]
    · filter_upwards [hs] with x hx
      rw [(hv (F x)).mpr hx, map_zero]
  have hinv := hq u u⁻¹
  rw [hu, zero_add, mul_inv_cancel] at hinv
  have h1 := hq 1 1
  rw [one_mul] at h1
  exact ⟨(hv _).mp hu, (hv (F u⁻¹)).mp (hinv.symm.trans
    (add_left_cancel (h1.symm.trans (add_zero _).symm)))⟩

private theorem matrix_lt {r : ℝ} (hr : 0 < r) (hlt : r < 1) {n : Type} [Fintype n]
    {A B : Matrix n n k} (ha : ∀ i j, ‖A i j‖ ≤ r) (hb : ∀ i j, ‖B i j‖ ≤ r) (i j : n) :
    ‖(A * B) i j‖ < r := by
  classical
  rw [Matrix.mul_apply]
  induction Finset.univ (α := n) using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, norm_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    apply (norm_add_le_max ..).trans_lt
    refine max_lt ?_ ih
    rw [norm_mul]
    exact (mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) hr.le).trans_lt
      ((mul_lt_mul_of_pos_right hlt hr).trans_eq (one_mul _))

theorem exists_open_detect [IsTopologicalGroup G] [Fact p.Prime]
    {V : FRep k G} (hV : V.IsContinuous) (hp : ‖(p : k)‖ < 1) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g ∈ H, Invisible p g → V.ρ g = 1 := by
  let b := Module.finBasis k V
  let M := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp V.ρ
  let d g := M g - 1
  have one : d 1 = 0 := by unfold d; rw [map_one, sub_self]
  have mul (g h) : d (g * h) - (d g + d h) = d g * d h := by
    unfold d
    rw [map_mul, sub_mul, mul_sub, mul_one, one_mul, sub_add_eq_sub_sub, sub_sub_sub_cancel_right]
  have cont (i j) : Continuous (fun g => d g i j) := by
    change Continuous (fun g => M g i j - _)
    apply Continuous.sub _ continuous_const
    simp only [M, MonoidHom.comp_apply]
    change Continuous (fun g => LinearMap.toMatrix b b (V.ρ g) i j)
    simp only [LinearMap.toMatrix_apply]
    exact hV (b j) (b.coord i)
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ g in 𝓝 1, ∀ i j, ‖d g i j‖ < r := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    exact (cont i j).norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖d 1 i j‖ < r
      rwa [one, Matrix.zero_apply, norm_zero]))
  let P (r : ℝ) g := ∀ i j, ‖d g i j‖ ≤ r
  have make (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g, g ∈ H ↔ P r g ∧ P r g⁻¹ := by
    have pmul {g h} (hg : P r g) (hh : P r h) : P r (g * h) := by
      intro i j
      rw [sub_eq_iff_eq_add.mp (mul g h), Matrix.add_apply, Matrix.add_apply]
      exact (norm_add_le_max ..).trans (max_le (matrix_lt hr hr' hg hh i j).le
        ((norm_add_le_max ..).trans (max_le (hg i j) (hh i j))))
    have p1 : P r 1 := fun i j => by
      rw [one, Matrix.zero_apply, norm_zero]
      exact hr.le
    let H : Subgroup G := {
      carrier := {g | P r g ∧ P r g⁻¹}
      one_mem' := ⟨p1, by rw [inv_one]; exact p1⟩
      mul_mem' := fun ha hb => ⟨pmul ha.1 hb.1, by rw [mul_inv_rev]; exact pmul hb.2 ha.2⟩
      inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
    }
    refine ⟨H, H.isOpen_of_mem_nhds (g := 1) ?_, fun _ => Iff.rfl⟩
    have hi : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using continuous_inv.tendsto (1 : G)
    filter_upwards [small r hr, hi.eventually (small r hr)] with g hg hg'
    exact ⟨fun i j => (hg i j).le, fun i j => (hg' i j).le⟩
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_between (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨H₀, ho₀, hH₀⟩ := make r₀ hr₀ hr₀'
  refine ⟨H₀, ho₀, fun g hg hi => (LinearMap.toMatrixAlgEquiv b).injective ?_⟩
  rw [map_one, ← sub_eq_zero]
  change d g = 0
  by_contra ne
  have : ∃ i j, 0 < ‖d g i j‖ := by
    by_contra! h
    exact ne (Matrix.ext (fun i j => norm_le_zero_iff.mp (h i j)))
  obtain ⟨i, j, hpos⟩ := this
  let f (z : _ × _) := max ‖d g z.1 z.2‖ ‖d g⁻¹ z.1 z.2‖
  have : Nonempty (Fin (Module.finrank k V)) := ⟨i⟩
  obtain ⟨z, hz⟩ := Finite.exists_max f
  let r := f z
  have hr : 0 < r := hpos.trans_le ((le_max_left ..).trans (hz (i, j)))
  have hr' : r < 1 := by
    obtain ⟨h₁, h₂⟩ := (hH₀ g).mp hg
    exact (max_le (h₁ _ _) (h₂ _ _)).trans_lt hr₀'
  obtain ⟨H, ho, hH⟩ := make r hr hr'
  have hm : g ∈ H := (hH g).mpr
    ⟨fun i j => (le_max_left ..).trans (hz (i, j)),
     fun i j => (le_max_right ..).trans (hz (i, j))⟩
  have hb (x : H) := ((hH _).mp x.property).1
  refine lt_irrefl r ?_
  apply max_lt_iff.mpr
  refine hi.approx hp ho hm hr (fun x => d x z.1 z.2) (fun x => hb x _ _) ?_ ?_
  · intro x y
    rw [Subgroup.coe_mul, ← Matrix.add_apply, ← Matrix.sub_apply, mul]
    exact matrix_lt hr hr' (hb x) (hb y) _ _
  · exact (continuous_subtype_val.tendsto (1 : H)).eventually
      ((small r hr).mono (fun x hx => hx _ _))

end OAI.NumberTheory.Langlands.LocalWD.Away
