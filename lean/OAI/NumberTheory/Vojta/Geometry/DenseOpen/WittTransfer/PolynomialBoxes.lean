module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds
import Mathlib.Combinatorics.Pigeonhole

/-!
# Polynomial boxes

With respect to finite algebra generators and coordinates, we consider a box:
the degree filtration on the polynomial algebra, with each generator and each
variable costing one unit. We compare with total degree and coefficient bounds.

We also prove the peeling lemma: a high box is spanned by q-th powers of
generators times a lower box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
open MvPolynomial
variable {σ : Type} [Fintype σ] {J : Type}
variable {k G : Type} [CommRing k] [CommRing G] [Algebra k G]


theorem peel [Fintype J] {t : J → G} {n q : ℕ} (h : Fintype.card J * q < q + n)
    {x : G} (hx : x ∈ Submodule.span k (Set.range t) ^ (q+n)) :
    ∃ y : J → G, (∀ j, y j ∈ Submodule.span k (Set.range t) ^ n) ∧
      x = ∑ j, t j ^ q * y j := by
  classical
  rw [Submodule.span_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hx
    choose g hg using hf
    obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g
      (n := q) (by simpa)
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hj.le
    have hprod : ∏ i ∈ s, f i = t j ^ q := by
      calc
        _ = ∏ _ ∈ s, t j := Finset.prod_congr rfl fun i hi => by
          rw [← hg, (Finset.mem_filter.mp (hs hi)).2]
        _ = _ := by simp [hcard]
    refine ⟨fun k => if k = j then ∏ i ∈ sᶜ, f i else 0, ?_, ?_⟩
    · intro k
      dsimp only
      split
      · rw [Submodule.span_pow]
        apply Submodule.subset_span
        simpa [Finset.card_compl, hcard] using Set.finsetProd_mem_finsetProd sᶜ
          (fun _ => Set.range t) f (fun i _ => ⟨_, hg i⟩)
      · exact Submodule.zero_mem _
    · rw [← s.prod_mul_prod_compl, hprod]
      simp
  | zero => exact ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨y, hy', rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨fun j => y j + z j, fun j => Submodule.add_mem _ (hy' j) (hz j),
      by simp [mul_add, Finset.sum_add_distrib]⟩
  | smul a _ _ hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨fun j => a • y j, fun j => Submodule.smul_mem _ _ (hy j),
      by simp [Finset.smul_sum]⟩

/-- Box generators: one, the specified constants and new linear coordinates. -/
def generators (t : J → G) (N : Matrix σ σ G) :
    Option (J ⊕ σ) → MvPolynomial σ G
  | none => 1
  | some (.inl j) => C (t j)
  | some (.inr a) => linSub N (X a)

variable (k) in
def pb (t : J → G) (N : Matrix σ σ G) : Submodule k (MvPolynomial σ G) :=
  Submodule.span k (Set.range (generators t N))

theorem gen_mem_pb (t : J → G) (N : Matrix σ σ G) (a) :
    generators t N a ∈ pb k t N := Submodule.subset_span ⟨_, rfl⟩

theorem one_le_pb (t : J → G) (N : Matrix σ σ G) :
    1 ≤ pb k t N := Submodule.one_le.mpr (gen_mem_pb t N none)

variable {t : J → G} {N : Matrix σ σ G} {p : MvPolynomial σ G} {n : ℕ}

theorem deg_of_mem_pb [Nontrivial G] (hp : p ∈ pb k t N ^ n) :
    p.totalDegree ≤ n := by
  suffices pb k t N ^ n ≤ (restrictTotalDegree σ G n).restrictScalars k from
    (mem_restrictTotalDegree ..).mp (this hp)
  rw [pb, Submodule.span_pow, Submodule.span_le]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hx
  apply (mem_restrictTotalDegree ..).mpr
  apply (totalDegree_finsetProd ..).trans
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans (by simp)
  intro i _
  obtain ⟨a, ha⟩ := hf i
  rw [← ha]
  rcases a with _|(_|a)
  · simp [generators]
  · simp [generators]
  · exact (totalDegree_linSub_le N (X a)).trans (by simp)

theorem pb_pow_le_coeffsIn (V : Submodule k G) (h1 : (1 : G) ∈ V)
    (ht : ∀ j, t j ∈ V) (hN : ∀ a b, N a b ∈ V) (n : ℕ) :
    pb k t N ^ n ≤ coeffsIn σ (V ^ n) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero, pow_zero, Submodule.one_le, ← map_one C, C_mem_coeffsIn]
    exact Submodule.one_le.mp le_rfl
  rw [coeffsIn_pow hn]
  apply pow_le_pow_left'
  rw [pb, Submodule.span_le]
  rintro _ ⟨(_|(_|a)), rfl⟩
  · change 1 ∈ coeffsIn σ V
    rwa [← map_one C, C_mem_coeffsIn]
  · exact C_mem_coeffsIn.mpr (ht _)
  · classical
    rw [generators, linSub_X]
    apply Submodule.sum_mem
    intro b _
    rw [mem_coeffsIn]
    intro d
    rw [coeff_C_mul, coeff_X]
    split <;> simp [hN]

theorem linSub_mem_pb {m : ℕ}
    (hc : ∀ d, AddMonoidAlgebra.coeff p d ∈ Submodule.span k (insert 1 (Set.range t)) ^ m)
    (hd : p.totalDegree ≤ n) :
    linSub N p ∈ pb k t N ^ (m+n) := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd'
  rw [monomial_eq, map_mul, linSub_C, pow_add]
  apply Submodule.mul_mem_mul
  · let f := IsScalarTower.toAlgHom k G (MvPolynomial σ G)
    suffices (Submodule.span k (insert 1 (Set.range t)) ^ m).map f.toLinearMap ≤
        pb k t N ^ m from this ⟨_, hc d, rfl⟩
    rw [Submodule.map_pow, Submodule.map_span]
    apply pow_le_pow_left'
    apply Submodule.span_le.mpr
    rintro _ ⟨_, (rfl | ⟨j, rfl⟩), rfl⟩
    · change C 1 ∈ pb k t N
      rw [map_one]
      exact gen_mem_pb _ _ none
    · exact gen_mem_pb _ _ (some (.inl j))
  · apply pow_le_pow_right' (one_le_pb (k := k) t N) ((le_totalDegree hd').trans hd)
    rw [Finsupp.prod, map_prod, Finsupp.sum]
    generalize d.support = s
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
      exact Submodule.one_le.mp le_rfl
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, map_pow]
      exact Submodule.mul_mem_mul
        (Submodule.pow_mem_pow _ (gen_mem_pb t N (some (.inr a))) _) ih

theorem fg_linSub (N : Matrix σ σ G) (n : ℕ) {V : Submodule k G} (hV : V.FG) :
    ∃ W : Submodule k G, W.FG ∧ ∀ p : MvPolynomial σ G,
      p.totalDegree ≤ n → p ∈ coeffsIn σ V → linSub N p ∈ coeffsIn σ W := by
  obtain ⟨s, rfl⟩ := hV
  let t : s → G := (↑)
  let W := Submodule.span k (insert 1 (Set.range t ∪ Set.range (Function.uncurry N)))
  have hW : W.FG :=
    Submodule.fg_span (((Set.finite_range _).union (Set.finite_range _)).insert _)
  have h : pb k t N ^ (1+n) ≤ coeffsIn σ (W ^ (1+n)) :=
    pb_pow_le_coeffsIn W
      (Submodule.subset_span (Or.inl rfl))
      (fun j => Submodule.subset_span (Or.inr (Or.inl ⟨j, rfl⟩)))
      (fun a b => Submodule.subset_span (Or.inr (Or.inr ⟨⟨a, b⟩, rfl⟩))) _
  refine ⟨_, hW.pow (1+n), fun p hd hc => h (linSub_mem_pb (fun d => ?_) hd)⟩
  rw [pow_one]
  refine Submodule.span_mono ?_ (mem_coeffsIn.mp hc d)
  intro x hx
  exact Or.inr ⟨⟨x, hx⟩, rfl⟩

theorem gen_mul_mem [DecidableEq σ] {M : Matrix σ σ G} (h : N * M = 1)
    (A : Subalgebra k G) (ht : ∀ j, t j ∈ A) (V : Submodule A G)
    (hp : p ∈ coeffsIn σ V) (i) :
    linSub M (generators t N i) * p ∈ coeffsIn σ V := by
  rcases i with _|(_|a)
  · simpa [generators]
  · rename_i j
    rw [generators, linSub_C, mem_coeffsIn]
    intro d
    rw [coeff_C_mul]
    exact V.smul_mem (⟨t j, ht j⟩ : A) (mem_coeffsIn.mp hp d)
  · rw [generators, ← AlgHom.comp_apply, ← linSub_mul, h, linSub_one, AlgHom.id_apply,
      mem_coeffsIn]
    intro d
    rw [coeff_X_mul']
    split
    · exact mem_coeffsIn.mp hp _
    · exact V.zero_mem

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
