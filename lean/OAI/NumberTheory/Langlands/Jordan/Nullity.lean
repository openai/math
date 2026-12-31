module

public import OAI.NumberTheory.Langlands.Jordan.SemisimpleAt
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Nullities and root multiplicities
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End

variable (A : End k V) (x : k)


theorem nullity_eq (n : ℕ) :
    nullity A x n = finrank k (LinearMap.ker ((A - x • 1) ^ n)) := by
  rw [nullity, genEigenspace_nat]

@[simp] theorem nullity_zero : nullity A x 0 = 0 := by
  rw [nullity, Nat.cast_zero, genEigenspace_zero, finrank_bot]

theorem nullity_one : nullity A x 1 = finrank k (A.eigenspace x) := by
  rw [nullity, Nat.cast_one]

theorem genEigenspace_mono : Monotone (fun n : ℕ => A.genEigenspace x n) :=
  fun _ _ h => (A.genEigenspace x).monotone (by exact_mod_cast h)

theorem genEigenspace_stable (n : ℕ)
    (h : A.genEigenspace x (n.succ : ℕ) ≤ A.genEigenspace x n) :
    A.genEigenspace x n = A.maxGenEigenspace x := by
  refine le_antisymm (A.genEigenspace_le_maximal ..) ?_
  rw [genEigenspace_nat]
  rw [genEigenspace_nat, genEigenspace_nat] at h
  intro v hv
  obtain ⟨m, hm⟩ := (A.mem_maxGenEigenspace x v).mp hv
  clear hv
  induction m generalizing v with
  | zero => simp [show v = 0 by simpa using hm]
  | succ m ih =>
    apply h
    rw [LinearMap.mem_ker, pow_succ, mul_apply]
    rw [pow_succ, mul_apply] at hm
    exact ih hm

variable [FiniteDimensional k V]

theorem nullity_mono : Monotone (nullity A x) :=
  fun _ _ h => Submodule.finrank_mono (genEigenspace_mono A x h)

theorem rank_add_nullity (n : ℕ) :
    finrank k (LinearMap.range ((A - x • 1) ^ n)) + nullity A x n = finrank k V := by
  rw [nullity_eq, LinearMap.finrank_range_add_finrank_ker]

theorem nullity_le_finrank (n : ℕ) : nullity A x n ≤ finrank k V :=
  Submodule.finrank_le _

theorem nullity_le_count_roots [DecidableEq k] (n : ℕ) :
    nullity A x n ≤ A.charpoly.roots.count x := by
  rw [Polynomial.count_roots]
  exact LinearMap.finrank_genEigenspace_le ..

theorem nullity_eq_count_roots_iff [DecidableEq k] (n : ℕ) :
    nullity A x n = A.charpoly.roots.count x ↔
      A.genEigenspace x n = A.maxGenEigenspace x := by
  rw [nullity, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  exact ⟨Submodule.eq_of_le_of_finrank_eq (A.genEigenspace_le_maximal ..),
    fun h => by rw [h]⟩

theorem genEigenspace_eq_max {n : ℕ} (hn : finrank k V ≤ n) :
    A.genEigenspace x n = A.maxGenEigenspace x := by
  refine le_antisymm (A.genEigenspace_le_maximal ..) ?_
  rw [maxGenEigenspace_eq_genEigenspace_finrank]
  exact genEigenspace_mono A x hn

theorem nullity_eq_count_roots [DecidableEq k] {n : ℕ} (hn : finrank k V ≤ n) :
    nullity A x n = A.charpoly.roots.count x :=
  (nullity_eq_count_roots_iff ..).mpr (genEigenspace_eq_max A x hn)

theorem nullity_eq_count_of_le [DecidableEq k] (n : ℕ)
    (h : nullity A x (n + 1) ≤ nullity A x n) :
    nullity A x n = A.charpoly.roots.count x := by
  rw [nullity_eq_count_roots_iff]
  apply genEigenspace_stable
  exact (Submodule.eq_of_le_of_finrank_le (genEigenspace_mono A x n.le_succ) h).ge

theorem nullity_of_notMem (h : x ∉ A.charpoly.roots) (n : ℕ) :
    nullity A x n = 0 := by
  classical
  simpa [h] using nullity_le_count_roots A x n

theorem nullity_pos_iff {n : ℕ} (hn : 0 < n) :
    0 < nullity A x n ↔ x ∈ A.charpoly.roots := by
  classical
  constructor
  · intro h
    exact Multiset.count_pos.mp (h.trans_le (nullity_le_count_roots ..))
  · intro h
    by_contra! hle
    have := nullity_eq_count_of_le A x 0 ((nullity_mono A x hn).trans (by rwa [nullity_zero]))
    rw [nullity_zero] at this
    exact (Multiset.count_pos.mpr h).ne this

theorem semisimpleAt_iff [DecidableEq k] :
    SemisimpleAt A x ↔ nullity A x 1 = A.charpoly.roots.count x := by
  rw [nullity_eq_count_roots_iff, Nat.cast_one]
  exact eq_comm

variable {A x}

theorem SemisimpleAt.nullity_eq_count_roots [DecidableEq k] (h : SemisimpleAt A x)
    {n : ℕ} (hn : 0 < n) :
    nullity A x n = A.charpoly.roots.count x :=
  le_antisymm (nullity_le_count_roots ..)
    (((semisimpleAt_iff ..).mp h).ge.trans (nullity_mono A x hn))

variable (A x)

omit [FiniteDimensional k V] in
theorem semisimpleAt_iff_sq :
    SemisimpleAt A x ↔ ∀ v, ((A - x • (1 : End k V)) ^ 2) v = 0 →
      (A - x • (1 : End k V)) v = 0 := by
  have he : SemisimpleAt A x ↔ A.genEigenspace x ((2 : ℕ) : ℕ∞) ≤
      A.genEigenspace x ((1 : ℕ) : ℕ∞) := by
    rw [SemisimpleAt, show A.eigenspace x = A.genEigenspace x ((1 : ℕ) : ℕ∞) by
      rw [Nat.cast_one]]
    exact ⟨fun h => h ▸ A.genEigenspace_le_maximal .., fun h => (genEigenspace_stable A x 1 h).symm⟩
  rw [he, genEigenspace_nat, genEigenspace_nat, pow_one]
  rfl

theorem semisimpleAt_iff_nullity :
    SemisimpleAt A x ↔ nullity A x 2 ≤ nullity A x 1 := by
  classical
  rw [semisimpleAt_iff]
  exact ⟨fun h => (nullity_le_count_roots ..).trans h.ge, nullity_eq_count_of_le A x 1⟩

theorem semisimpleAt_of_notMem (h : x ∉ A.charpoly.roots) : SemisimpleAt A x := by
  rw [semisimpleAt_iff_nullity, nullity_of_notMem A x h]
  exact Nat.zero_le _

end OAI.NumberTheory.Langlands.Jordan

/-!
## Intertwining maps and nullities
-/

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End Function

variable {W : Type*} [AddCommGroup W] [Module k W]
  {A : End k V} {B : End k W}

section Intertwine
variable (f : V →ₗ[k] W) (hf : Semiconj f A B)
include hf

theorem intertwine_shift (x : k) :
    Semiconj f (A - x • 1 : End k V) (B - x • 1 : End k W) := by
  intro v
  simp [hf v]

theorem intertwine_pow (n : ℕ) : Semiconj f (A ^ n : End k V) (B ^ n : End k W) := by
  intro v
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply, hf, ih, pow_succ', mul_apply]

theorem intertwine_shift_pow (x : k) (n : ℕ) :
    Semiconj f ((A - x • 1) ^ n : End k V) ((B - x • 1) ^ n : End k W) :=
  intertwine_pow f (intertwine_shift f hf x) n

theorem maps_gen (x : k) (n : ℕ) {v : V} (hv : v ∈ A.genEigenspace x n) :
    f v ∈ B.genEigenspace x n := by
  rw [genEigenspace_nat, LinearMap.mem_ker] at hv ⊢
  rw [← intertwine_shift_pow f hf, hv, map_zero]

theorem maps_max (x : k) {v : V} (hv : v ∈ A.maxGenEigenspace x) :
    f v ∈ B.maxGenEigenspace x := by
  rw [mem_maxGenEigenspace] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  exact ⟨n, by rw [← intertwine_shift_pow f hf, hn, map_zero]⟩

theorem SemisimpleAt.of_injective (hi : Injective f) {x : k}
    (h : SemisimpleAt B x) : SemisimpleAt A x := by
  refine le_antisymm ?_ eigenspace_le_maxGenEigenspace
  intro v hv
  have hfv := maps_max f hf x hv
  rw [h, mem_eigenspace_iff] at hfv
  rw [mem_eigenspace_iff]
  apply hi
  rw [hf, hfv, map_smul]

theorem nullity_le_of_injective [FiniteDimensional k W] (hi : Injective f) (x : k) (n : ℕ) :
    nullity A x n ≤ nullity B x n := by
  unfold nullity
  exact LinearMap.finrank_le_finrank_of_injective (f := f.restrict (fun _ => maps_gen f hf x n))
    (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)))

end Intertwine

theorem semiconj_symm (e : V ≃ₗ[k] W) (he : Semiconj e A B) : Semiconj e.symm B A := by
  intro w
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

theorem gen_iff (e : V ≃ₗ[k] W) (he : Semiconj e A B) (x : k) (n : ℕ) (v : V) :
    v ∈ A.genEigenspace x n ↔ e v ∈ B.genEigenspace x n := by
  refine ⟨maps_gen e.toLinearMap he _ _, fun h => ?_⟩
  simpa using maps_gen e.symm.toLinearMap (semiconj_symm e he) x n h

theorem nullity_congr (e : V ≃ₗ[k] W) (he : Semiconj e A B) (x : k) (n : ℕ) :
    nullity A x n = nullity B x n := by
  unfold nullity
  refine (e.ofSubmodules _ _ ?_).finrank_eq
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (gen_iff e he x n v).mp hv
  · obtain ⟨v, rfl⟩ := e.surjective w
    exact fun h => ⟨v, (gen_iff e he x n v).mpr h, rfl⟩

theorem nullity_conj (e : V ≃ₗ[k] W) (A : End k V) (x : k) (n : ℕ) :
    nullity (e.conj A) x n = nullity A x n := by
  symm
  refine nullity_congr e (fun v => ?_) x n
  simp

theorem count_congr (e : V ≃ₗ[k] W) (he : Semiconj e A B) (x : k) (m : ℕ) :
    count A x m = count B x m := by
  simp only [count, nullity_congr e he]

theorem semisimpleAt_congr (e : V ≃ₗ[k] W) (he : Semiconj e A B) (x : k) :
    SemisimpleAt A x ↔ SemisimpleAt B x :=
  ⟨SemisimpleAt.of_injective e.symm.toLinearMap (semiconj_symm e he) e.symm.injective,
    SemisimpleAt.of_injective e.toLinearMap he e.injective⟩

end OAI.NumberTheory.Langlands.Jordan

/-!
## Total dimensions of the primary spaces
-/

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End

variable [FiniteDimensional k V] (A : End k V)

theorem iSup_eq_top_of_finrank {ι : Type*} [Fintype ι] (p : ι → Submodule k V)
    (h : iSupIndep p) (hd : ∑ i, finrank k (p i) = finrank k V) :
    (⨆ i, p i) = ⊤ := by
  let f : (∀ i, p i) →ₗ[k] V :=
    { toFun := fun v => ∑ i, (v i).val
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => (Finset.smul_sum ..).symm }
  have hf : Function.Surjective f := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rwa [finrank_pi_fintype])]
    intro x y he
    change ∑ i, (x i).val = ∑ i, (y i).val at he
    rw [iSupIndep_iff_finsetSum_eq_imp_eq] at h
    exact funext fun i => Subtype.ext (h _ _ _
      (fun j _ => ⟨(x j).property, (y j).property⟩) he i (Finset.mem_univ _))
  refine top_unique fun v _ => ?_
  obtain ⟨x, rfl⟩ := hf v
  exact Submodule.sum_mem _ (fun i _ => le_iSup p i (x i).property)

variable (hA : A.charpoly.Splits) (s : Finset k)
    (hs : ∀ x ∈ A.charpoly.roots, x ∈ s)
include hA hs

theorem sum_count_roots [DecidableEq k] :
    ∑ x : s, A.charpoly.roots.count x.val = finrank k V := by
  rw [← LinearMap.charpoly_natDegree A, hA.natDegree_eq_card_roots,
    ← Multiset.sum_count_eq_card hs]
  exact Finset.sum_attach s (fun x => A.charpoly.roots.count x)

theorem sum_finrank_max :
    ∑ x : s, finrank k (A.maxGenEigenspace x.val) = finrank k V := by
  classical
  simpa only [LinearMap.finrank_maxGenEigenspace_eq, Polynomial.count_roots] using
    sum_count_roots A hA s hs

theorem iSup_max_finset :
    (⨆ x : s, A.maxGenEigenspace x.val) = ⊤ :=
  iSup_eq_top_of_finrank _ (A.independent_maxGenEigenspace.comp Subtype.val_injective)
    (sum_finrank_max A hA s hs)

omit hs in
theorem iSup_max : (⨆ x, A.maxGenEigenspace x) = ⊤ := by
  classical
  refine top_unique ?_
  rw [← iSup_max_finset A hA A.charpoly.roots.toFinset (fun _ => Multiset.mem_toFinset.mpr)]
  exact iSup_le fun x => le_iSup _ x.val

end OAI.NumberTheory.Langlands.Jordan
