module

public import OAI.NumberTheory.Langlands.Jordan.Count
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Existence of Jordan bases with prescribed counts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

open Module End

/-- Block indices with eigenvalues from s, lengths ≤ b, counts c. -/
abbrev Blocks (s : Finset k) (b : ℕ) (c : k → ℕ → ℕ) :=
  (x : s) × (m : Fin b) × Fin (c x m)

namespace BuildBasis

variable (A : End k V) (c : k → ℕ → ℕ) (hc : count A = c)

abbrev shift (x : k) := A - x • (1 : End k V)


def heads (hc : count A = c) (x : k) (m : ℕ) :
    Basis (Fin (c x m)) k (Head (shift A x) m) :=
  finBasisOfFinrankEq _ _ ((count_eq A x m).symm.trans (by rw [hc]))

def start (hc : count A = c) (x : k) (m : ℕ) (i : Fin (c x m)) : K (shift A x) (m + 1) :=
  (projHead_surjective (shift A x) m (heads A c hc x m i)).choose

theorem proj_start (x : k) (m : ℕ) (i : Fin (c x m)) :
    projHead (shift A x) m (start A c hc x m i) = heads A c hc x m i :=
  (projHead_surjective (shift A x) m (heads A c hc x m i)).choose_spec

theorem lift_in (x : k) (m : ℕ) (S : Submodule k V)
    (h : ∀ i, (start A c hc x m i).val ∈ S) (v : Head (shift A x) m) :
    ∃ y, y.val ∈ S ∧ projHead (shift A x) m y = v := by
  refine ⟨∑ i, ((heads A c hc x m).repr v) i • start A c hc x m i, ?_, ?_⟩
  · rw [Submodule.coe_sum]
    exact S.sum_mem (fun i _ => S.smul_mem _ (h i))
  · simp only [map_sum, map_smul, proj_start, Basis.sum_repr]

def vec (hc : count A = c) (x : k) (m : ℕ) (i : Fin (c x m)) (j : ℕ) :=
  (shift A x ^ j) (start A c hc x m i).val

theorem next (x : k) (m : ℕ) (i : Fin (c x m)) (j : ℕ) :
    A (vec A c hc x m i j) = x • vec A c hc x m i j + vec A c hc x m i (j + 1) := by
  rw [← sub_eq_iff_eq_add']
  unfold vec
  rw [pow_succ']; rfl

theorem last (x : k) (m : ℕ) (i : Fin (c x m)) :
    A (vec A c hc x m i m) = x • vec A c hc x m i m := by
  have : vec A c hc x m i (m + 1) = 0 := (start A c hc x m i).property
  rw [next, this, add_zero]

variable (s : Finset k) (b : ℕ)

abbrev Pos := (i : Blocks s b c) × Fin (i.2.1.val + 1)

def family (hc : count A = c) (p : Pos c s b) : V :=
  vec A c hc p.1.1 p.1.2.1 p.1.2.2 p.2

theorem span (hA : A.charpoly.Splits) (hs : ∀ x ∈ A.charpoly.roots, x ∈ s)
    (hb : finrank k V ≤ b) :
    ⊤ ≤ Submodule.span k (Set.range (family A c s b hc)) := by
  let S := Submodule.span k (Set.range (family A c s b hc))
  have hv (x : s) (m : Fin b) (i : Fin (c x m)) (j : ℕ) (hj : j ≤ m) :
      vec A c hc x m i j ∈ S :=
    Submodule.subset_span ⟨⟨⟨x, m, i⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩, rfl⟩
  have hS : S ≤ S.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨x, m, i⟩, ⟨j, hj⟩⟩, rfl⟩
    change A (vec A c hc x m i j) ∈ S
    change j < m.val + 1 at hj
    have hv' := S.smul_mem x.val (hv x m i j (by omega))
    obtain rfl | hlt := eq_or_lt_of_le (show j ≤ m.val by omega)
    · rwa [last]
    · rw [next]
      exact S.add_mem hv' (hv x m i _ hlt)
  rw [← iSup_max_finset A hA s hs]
  refine iSup_le fun x => ?_
  have hk (n : ℕ) (hn : finrank k V ≤ n) :
      K (shift A x) n = A.maxGenEigenspace x := by
    rw [← genEigenspace_eq_max A x hn, genEigenspace_nat]
  rw [← hk b hb]
  apply span_heads _ (by rw [hk _ hb, hk _ (by omega)]) S
  · exact fun v hv => S.sub_mem (hS hv) (S.smul_mem _ hv)
  · intro m hm
    refine lift_in A c hc x m S (fun i => ?_)
    simpa [vec] using hv x ⟨m, hm⟩ i 0 (by omega)

include hc in
theorem card_pos (hA : A.charpoly.Splits) (hs : ∀ x ∈ A.charpoly.roots, x ∈ s)
    (hb : finrank k V ≤ b) :
    Fintype.card (Pos c s b) = finrank k V := by
  classical
  subst c
  unfold Pos Blocks
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  rw [← sum_count_roots A hA s hs]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum_count_mul A x hb]
  exact Finset.sum_congr rfl fun m _ => mul_comm ..

end BuildBasis

open BuildBasis

theorem exists_jordanBasis (A : End k V) (hA : A.charpoly.Splits)
    (s : Finset k) (hs : ∀ x ∈ A.charpoly.roots, x ∈ s)
    (b : ℕ) (hb : finrank k V ≤ b)
    (c : k → ℕ → ℕ) (hc : count A = c) :
    Nonempty (JordanBasis A (fun i : Blocks s b c => i.1.val) (fun i => i.2.1.val)) := by
  have hs' := span A c hc s b hA hs hb
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs' (card_pos A c hc s b hA hs hb)
  refine ⟨Basis.mk hi hs', ?_, ?_⟩
  · intro i j
    rw [Basis.coe_mk]
    exact next A c hc i.1 i.2.1 i.2.2 j
  · intro i
    rw [Basis.coe_mk]
    exact last A c hc i.1 i.2.1 i.2.2

end OAI.NumberTheory.Langlands.Jordan

/-!
## Similarity classification by nullities
-/

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End Function

variable {W : Type*} [AddCommGroup W] [Module k W] {A : End k V} {B : End k W}
  {ι : Type*} {a : ι → k} {m : ι → ℕ}

theorem JordanBasis.similar (p : JordanBasis A a m) (q : JordanBasis B a m) :
    ∃ e : V ≃ₗ[k] W, Semiconj e A B := by
  let e := p.basis.equiv q.basis (Equiv.refl _)
  have he (i) : e (p.basis i) = q.basis i := by simp [e]
  refine ⟨e, fun v => ?_⟩
  have h : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap := by
    refine p.basis.ext ?_
    rintro ⟨i, j⟩
    change e (A (p.basis ⟨i, j⟩)) = B (e (p.basis ⟨i, j⟩))
    cases j using Fin.lastCases with
    | last => rw [p.last, map_smul, he, q.last]
    | cast _ => rw [p.step, map_add, map_smul, he, he, q.step]
  exact DFunLike.congr_fun h v

variable [FiniteDimensional k V] [FiniteDimensional k W]
  (A B) (hA : A.charpoly.Splits) (hB : B.charpoly.Splits)
include hA hB

theorem similar_iff_count :
    (∃ e : V ≃ₗ[k] W, Semiconj e A B) ↔ count A = count B := by
  constructor
  · rintro ⟨e, he⟩; exact funext fun x => funext (count_congr e he x)
  · intro hc
    classical
    let s := (A.charpoly.roots + B.charpoly.roots).toFinset
    let b := max (finrank k V) (finrank k W)
    obtain ⟨p⟩ := exists_jordanBasis A hA s
      (fun _ h => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl h)))
      b (le_max_left ..) _ hc
    obtain ⟨q⟩ := exists_jordanBasis B hB s
      (fun _ h => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr h)))
      b (le_max_right ..) _ rfl
    exact p.similar q

theorem similar_iff_nullity :
    (∃ e : V ≃ₗ[k] W, Semiconj e A B) ↔ nullity A = nullity B := by
  rw [similar_iff_count A B hA hB, funext_iff, funext_iff (f := nullity A)]
  exact forall_congr' fun x => (nullity_eq_iff_count ..).symm

end OAI.NumberTheory.Langlands.Jordan
