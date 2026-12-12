module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A pencil lemma on eventual vanishing

Suppose we have a sequence of finite-dimensional spaces, and commuting
operators of degree +1 parameterized linearly by a vector space. Suppose
that in the kernel of any functional we can find an operator that
eventually surjects. Over an algebraically closed field this implies the
spaces in high degrees vanish.
-/

public section

open Filter Function Module

variable {k : Type*} [Field k] [IsAlgClosed k]

namespace Module.End

/-- Simultaneous eigenvector for commuting endomorphisms. -/
theorem exists_joint_eigenvector {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] {ι : Type*}
    (f : ι → End k V) (h : ∀ i j, Commute (f i) (f j)) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, ∃ c : k, f i x = c • x := by
  let S := {U : Submodule k V | U ≠ ⊥ ∧ ∀ i, ∀ x ∈ U, f i x ∈ U}
  have : WellFoundedLT (Submodule k V) :=
    (show StrictMono (fun U : Submodule k V ↦ finrank k U) from
      fun _ _ ↦ Submodule.finrank_lt_finrank_of_lt).wellFoundedLT
  obtain ⟨U, ⟨hn, hU⟩, hm⟩ := wellFounded_lt.has_min S ⟨⊤, top_ne_bot, fun _ _ _ ↦ trivial⟩
  have := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨x, hne, fun i ↦ ?_⟩
  let g : End k U := (f i).restrict (fun x ↦ hU i x)
  obtain ⟨c, hc⟩ := g.exists_eigenvalue
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  let W := U ⊓ (f i).eigenspace c
  have yw : y.val ∈ W :=
    ⟨y.property, mem_eigenspace_iff.mpr (congrArg Subtype.val hy.apply_eq_smul)⟩
  have hW : W ∈ S := by
    refine ⟨fun e ↦ hy.2 (Subtype.ext ((show y.val ∈ (⊥ : Submodule k V) by rwa [← e]))), ?_⟩
    rintro j z ⟨zu, ze⟩
    refine ⟨hU j z zu, mem_eigenspace_iff.mpr ?_⟩
    rw [show f i (f j z) = f j (f i z) from DFunLike.congr_fun (h i j).eq _,
      mem_eigenspace_iff.mp ze, map_smul]
  have eq : W = U := (show W ≤ U from inf_le_left).eq_of_not_lt (hm W hW)
  rw [← eq] at hx
  exact ⟨c, mem_eigenspace_iff.mp hx.2⟩

end Module.End

namespace OAI.NumberTheory.Transcendence.Analytic

theorem pencil_vanish {P : Type*} [AddCommGroup P] [Module k P]
    (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
    [∀ n, FiniteDimensional k (M n)]
    (L : ∀ n, P →ₗ[k] M n →ₗ[k] M (n+1))
    (comm : ∀ n p q x, L (n+1) p (L n q x) = L (n+1) q (L n p x))
    (h : ∀ χ : P →ₗ[k] k, ∃ p, χ p = 0 ∧ ∀ᶠ n in atTop, Surjective (L n p)) :
    ∀ᶠ n in atTop, Subsingleton (M n) := by
  obtain ⟨a, -, ha⟩ := h 0
  -- Stabilize using a single direction and the minimum dimension in the tail.
  let r n := finrank k (M n)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ha
  obtain ⟨d, hmd, hmin⟩ := (measure r).wf.has_min (Set.Ici m) ⟨m, Nat.le_refl m⟩
  change m ≤ d at hmd
  have hr (n) (hn : d ≤ n) : r n = r d := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have mn := le_trans hmd hn
      exact le_antisymm ((LinearMap.finrank_le_finrank_of_surjective
        (hm n mn)).trans_eq ih) (le_of_not_gt (hmin _ (Nat.le_succ_of_le mn)))
  have eq (n) (hn : d ≤ n) (p : P) : Injective (L n p) ↔ Surjective (L n p) :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hr _ hn).trans (hr _ (Nat.le_succ_of_le hn)).symm)
  have bij (n) (hn : d ≤ n) : Bijective (L n a) :=
    have hs := hm n (hmd.trans hn)
    ⟨(eq n hn a).mpr hs, hs⟩
  filter_upwards [eventually_ge_atTop d] with n hn
  -- Surjectivity in any later degree implies injectivity here by transport.
  have stable (p) (hp : ∀ᶠ t in atTop, Surjective (L t p)) : Injective (L n p) := by
    obtain ⟨t, ht, hs⟩ := ((eventually_ge_atTop n).and hp).exists
    induction ht using Nat.decreasingInduction with
    | self => exact (eq _ hn _).mpr hs
    | of_succ n _ ih =>
      intro x y e
      apply (bij n hn).1
      apply ih (Nat.le_succ_of_le hn)
      rw [comm _ p a, comm _ p a, e]
  -- Thus in this fixed degree we can work with a commuting family.
  let e := LinearEquiv.ofBijective _ (bij n hn)
  let f (p : P) : End k (M n) := e.symm.toLinearMap.comp (L n p)
  have mul (p) (x) : L n a (f p x) = L n p x := e.apply_symm_apply _
  have mul2 (p q) (x) :
      L (n+1) a (L n a ((f p * f q) x)) = L (n+1) p (L n q x) := by
    change L _ _ (L _ _ (f p (f q x))) = _
    rw [mul, comm, mul]
  have c (p q) : Commute (f p) (f q) := by
    unfold Commute SemiconjBy
    ext x
    apply (bij n hn).1
    apply (bij _ (Nat.le_succ_of_le hn)).1
    rw [mul2, mul2, comm]
  rcases subsingleton_or_nontrivial (M n) with hn'|hne
  · exact hn'
  exfalso
  obtain ⟨x, hx, hv⟩ := Module.End.exists_joint_eigenvector f c
  choose bval hv using hv
  let χ : P →ₗ[k] k :=
    { toFun := bval
      map_add' := fun p q ↦ by
        apply smul_left_injective k hx
        simp only [add_smul, ← hv]
        apply (bij n hn).1
        rw [map_add, mul, mul, mul, map_add]
        rfl
      map_smul' := fun b p ↦ by
        apply smul_left_injective k hx
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, ← hv]
        apply (bij n hn).1
        rw [map_smul, mul, mul, map_smul]
        rfl }
  obtain ⟨p, hp, hs⟩ := h χ
  apply hx
  apply stable p hs
  rw [← mul, hv, show bval p = 0 from hp, zero_smul, map_zero, map_zero]

theorem pencil_fill {P : Type*} [AddCommGroup P] [Module k P]
    (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
    [∀ n, FiniteDimensional k (M n)]
    (N : ∀ n, Submodule k (M n))
    (L : ∀ n, P → M n →ₗ[k] M (n+1))
    (add : ∀ n p q x, L n (p + q) x = L n p x + L n q x)
    (smul : ∀ n (a : k) p x, L n (a • p) x = a • L n p x)
    (comm : ∀ n p q x, L (n+1) p (L n q x) = L (n+1) q (L n p x))
    (stable : ∀ n p, ∀ x ∈ N n, L n p x ∈ N (n+1))
    (h : ∀ χ : P →ₗ[k] k, ∃ p, χ p = 0 ∧
      ∀ᶠ n in atTop, ∀ y, ∃ x, y - L n p x ∈ N (n+1)) :
    ∀ᶠ n in atTop, ∀ x, x ∈ N n := by
  let Q (n) := M n ⧸ N n
  let A (n : ℕ) : P →ₗ[k] Q n →ₗ[k] Q (n+1) :=
    { toFun := fun p ↦ (N n).mapQ _ (L n p) (stable n p)
      map_add' := fun p q ↦ LinearMap.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := (N n).mkQ_surjective x
        exact congrArg ((N _).mkQ) (add n p q x)
      map_smul' := fun a p ↦ LinearMap.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := (N n).mkQ_surjective x
        exact congrArg ((N _).mkQ) (smul n a p x) }
  refine (pencil_vanish Q A ?_ ?_).mono fun n hn x ↦
    (Submodule.Quotient.mk_eq_zero _).mp (hn.elim _ _)
  · intro n p q x
    obtain ⟨x, rfl⟩ := (N n).mkQ_surjective x
    exact congrArg ((N _).mkQ) (comm n p q x)
  · intro χ
    obtain ⟨p, hp, hs⟩ := h χ
    refine ⟨p, hp, hs.mono fun n hn y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (N _).mkQ_surjective y
    obtain ⟨x, hx⟩ := hn y
    exact ⟨(N n).mkQ x, (Submodule.Quotient.eq _ |>.mpr hx).symm⟩

end OAI.NumberTheory.Transcendence.Analytic
