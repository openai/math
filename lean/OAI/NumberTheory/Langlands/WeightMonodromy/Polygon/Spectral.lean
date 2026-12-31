module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import OAI.NumberTheory.Langlands.WD.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import OAI.NumberTheory.Langlands.CommonPower
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Jordan.WeightFunction

/-!
# Spectral cuts and Frobenius powers

* Criterion for the image of an intertwiner to be a given spectral cut.
* Independence of Frobenius lift for real measurements and spectral cuts.
* A simple isolated eigenvalue gives a Weil subcharacter killed by monodromy
  when there is no possible monodromy target.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Module End Function

variable {k : Type} [Field k]

section

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (A : End k V) (B : End k W)

noncomputable def cut (P : k → Prop) : Submodule k V :=
  ⨆ x, ⨆ (_ : P x), A.maxGenEigenspace x

lemma max_le_cut {P : k → Prop} {x} (h : P x) : A.maxGenEigenspace x ≤ cut A P :=
  le_iSup₂_of_le x h le_rfl

variable [FiniteDimensional k V] [FiniteDimensional k W]

lemma max_bot {x} (hx : x ∉ A.charpoly.roots) : A.maxGenEigenspace x = ⊥ := by
  classical
  rw [← Submodule.finrank_eq_zero, LinearMap.finrank_maxGenEigenspace_eq,
    ← Polynomial.count_roots, Multiset.count_eq_zero]
  exact hx


lemma cut_mono {P Q : k → Prop} (h : ∀ x ∈ A.charpoly.roots, P x → Q x) :
    cut A P ≤ cut A Q := by
  refine iSup₂_le fun x hx ↦ ?_
  by_cases hm : x ∈ A.charpoly.roots
  · exact max_le_cut _ (h x hm hx)
  rw [max_bot A hm]
  exact bot_le

lemma cut_congr {P Q : k → Prop} (h : ∀ x ∈ A.charpoly.roots, P x ↔ Q x) :
    cut A P = cut A Q :=
  le_antisymm (cut_mono _ fun x hx ↦ (h x hx).mp) (cut_mono _ fun x hx ↦ (h x hx).mpr)

open Jordan

variable [IsAlgClosed k]

lemma range_eq_cut (P : k → Prop) [DecidablePred P]
    (f : V →ₗ[k] W) (hf : Semiconj f A B) (hi : Injective f)
    (hr : A.charpoly.roots = B.charpoly.roots.filter P) :
    LinearMap.range f = cut B P := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine max_induction A v (fun x v hv ↦ ?_) (fun x y hx hy ↦ ?_)
    · by_cases hm : x ∈ A.charpoly.roots
      · rw [hr, Multiset.mem_filter] at hm
        exact max_le_cut _ hm.2 (maps_max f hf x hv)
      rw [max_bot A hm] at hv
      rw [show v = 0 from hv, map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ hx hy
  refine iSup₂_le fun x hx ↦ ?_
  have hs : (A.maxGenEigenspace x).map f = B.maxGenEigenspace x := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact maps_max f hf x hv

    classical
    rw [← (Submodule.equivMapOfInjective f hi _).finrank_eq,
      LinearMap.finrank_maxGenEigenspace_eq, LinearMap.finrank_maxGenEigenspace_eq,
      ← Polynomial.count_roots, ← Polynomial.count_roots, hr, Multiset.count_filter, ite_eq_left hx]
  rw [← hs]
  rintro _ ⟨v, -, rfl⟩
  exact ⟨v, rfl⟩


private lemma cut_eq (P : k → Prop) [DecidablePred P] :
    cut A P = LinearMap.range (weightEnd A fun x ↦ if P x then 1 else 0) := by
  apply le_antisymm
  · refine iSup₂_le fun x hx v hv ↦ ⟨v, ?_⟩
    rw [weightEnd_apply _ _ hv, ite_eq_left hx, one_smul]
  rintro _ ⟨v, rfl⟩
  refine max_induction A v (fun x v hv ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [weightEnd_apply _ _ hv]
    split
    · rename_i h
      rw [one_smul]
      exact max_le_cut A h hv
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ hx hy

lemma cut_pow (P : k → Prop) (n : ℕ) :
    cut (A ^ n) P = cut A (fun x ↦ P (x ^ n)) := by
  classical
  rw [cut_eq, cut_eq]
  refine congrArg _ (max_ext A fun x v hv ↦ ?_)
  have hv' : v ∈ (A ^ n).maxGenEigenspace (x ^ n) := by
    rw [← eigenspace_ss, ss_pow]
    rw [← eigenspace_ss] at hv
    by_cases e : v = 0
    · rw [e]; exact Submodule.zero_mem _
    exact mem_eigenspace_iff.mpr (HasEigenvector.pow_apply ⟨hv, e⟩ n)
  rw [weightEnd_apply _ _ hv, weightEnd_apply _ _ hv']

end


open WeilDegree
variable [CharZero k] [IsAlgClosed k]
variable {G : Type} [Group G] [TopologicalSpace G] [WeilDegree G]
variable (D : WD k G) (f : k → ℝ) (hp : ∀ x (n : ℕ), f (x ^ n) = n * f x)
include hp

lemma common_measure {g h : G} (e : deg g = deg h) :
    (D.r.roots g).map f = (D.r.roots h).map f := by
  obtain ⟨n, hn, he⟩ := D.openKer.exists_power
  have er : D.r.roots (g ^ n) = D.r.roots (h ^ n) := by
    rw [FRep.roots, FRep.roots, FRep.charpoly, FRep.charpoly, map_pow, map_pow, he g h e]
  rw [FRep.roots_pow, FRep.roots_pow] at er
  have eq := congrArg (Multiset.map f) er
  refine Multiset.map_injective (mul_right_injective₀
    (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)) ?_
  simpa only [Multiset.map_map, Function.comp_def, hp] using eq

lemma common_cut {g h : G} (e : deg g = deg h) (P : ℝ → Prop) :
    cut (D.r.ρ g) (fun x ↦ P (f x)) = cut (D.r.ρ h) (fun x ↦ P (f x)) := by
  obtain ⟨n, hn, he⟩ := D.openKer.exists_power

  have eq := congrArg (cut · (fun x ↦ P (f x / n))) (he g h e)
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [cut_pow, hp, mul_div_cancel_left₀ _ hne] using eq


open Filter Topology

lemma eigenline (g : G) (hg : deg g = 1) (x : k)
    (hx : (D.r.roots g).filter (fun y ↦ f y = f x) = {x})
    (hn : q G * x ∉ D.r.roots g) :
    ∃ L : G →* k, L g = x ∧ (∀ᶠ w in 𝓝 1, L w = 1) ∧
      ∃ v : D, v ≠ 0 ∧ D.N v = 0 ∧ ∀ w, D.r.ρ w v = L w • v := by
  classical
  let A : End k D := D.r.ρ g
  have hm : x ∈ A.charpoly.roots :=
    (Multiset.mem_filter.mp (hx.symm ▸ Multiset.mem_singleton_self x)).1
  have eig : A.HasEigenvalue x :=
    (hasEigenvalue_iff_isRoot_charpoly A x).mpr (Polynomial.isRoot_of_mem_roots hm)
  obtain ⟨v, hv, hne⟩ := eig.exists_hasEigenvector
  have ev : D.r.ρ g v = x • v := mem_eigenspace_iff.mp hv
  have nzero : D.N v = 0 := by
    have hm' : D.N v ∈ A.eigenspace (q G * x) := by
      apply mem_eigenspace_iff.mpr
      change D.r.ρ g _ = _
      rw [D.relation, ev, hg, zpow_one, map_smul, mul_smul]
    have hv' := eigenspace_le_maxGenEigenspace hm'
    rw [max_bot A hn] at hv'
    exact hv'
  let M := A.maxGenEigenspace x
  have d : finrank k M = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots]
    have h := congrArg (Multiset.count x) hx
    change (D.r.roots g).count x = 1
    simpa [Multiset.count_filter] using h

  have sub : cut (D.r.ρ g) (fun y ↦ f y = f x) ≤ M := by
    refine iSup₂_le fun y ey ↦ ?_
    by_cases h : y ∈ D.r.roots g
    · have e : y ∈ ({x} : Multiset k) := by
        rw [← hx]
        exact Multiset.mem_filter.mpr ⟨h, ey⟩
      rw [Multiset.mem_singleton.mp e]
    · rw [max_bot A h]
      exact bot_le
  have ex (w : G) : ∃ a : k, D.r.ρ w v = a • v := by
    have h : D.r.ρ w v ∈ M := by
      apply sub
      have e : deg g = deg (w * g * w⁻¹) := by simp
      rw [common_cut D f hp e (· = f x)]
      apply max_le_cut (D.r.ρ (w * g * w⁻¹)) (P := fun y ↦ f y = f x) (x := x) rfl
      apply eigenspace_le_maxGenEigenspace
      rw [mem_eigenspace_iff, ← mul_apply, ← map_mul, inv_mul_cancel_right,
          map_mul, mul_apply, ev, map_smul]
    let v' : M := ⟨v, eigenspace_le_maxGenEigenspace hv⟩
    have hn' : v' ≠ 0 := fun e ↦ hne (congrArg Subtype.val e)
    obtain ⟨a, ea⟩ := exists_smul_eq_of_finrank_eq_one d hn' ⟨_, h⟩
    exact ⟨a, congrArg Subtype.val ea.symm⟩
  choose L hL using ex
  have inj : Injective (fun a : k ↦ a • v) := smul_left_injective k hne

  have hz {w} (h : D.r.ρ w = 1) : L w = 1 :=
    inj (by beta_reduce; rw [← hL, h, one_apply, one_smul])
  let χ : G →* k :=
    { toFun := L
      map_one' := hz (map_one _)
      map_mul' := fun a b ↦ inj (by
        beta_reduce
        rw [← hL, map_mul, mul_apply, hL, map_smul, hL, ← mul_smul, mul_comm]) }
  refine ⟨χ, inj ((hL g).symm.trans ev), ?_, v, hne, nzero, hL⟩
  have h : IsOpen (D.r.ρ.ker : Set G) := D.openKer
  filter_upwards [h.mem_nhds (show (1 : G) ∈ D.r.ρ.ker from D.r.ρ.ker.one_mem)] with w hw
  exact hz hw

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

