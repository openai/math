module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Basic lemmas for the growth API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial

section linSub
variable {σ τ υ R : Type} [CommRing R]

variable [Fintype τ] [Fintype υ]

theorem linSub_X (M : Matrix σ τ R) (i : σ) :
    linSub M (X i) = ∑ j, C (M i j) * X j := aeval_X _ _

theorem linSub_C (M : Matrix σ τ R) (c : R) :
    linSub M (C c) = C c := aeval_C _ _

theorem linSub_one [DecidableEq τ] :
    linSub (R := R) (τ := τ) 1 = AlgHom.id R _ := by
  ext i
  simp [linSub_X, Matrix.one_apply]

theorem linSub_mul (M : Matrix σ τ R) (N : Matrix τ υ R) :
    linSub (M * N) = (linSub N).comp (linSub M) := by
  ext i
  simp only [linSub_X, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, AlgHom.comp_apply,
    linSub_C, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]

theorem totalDegree_linSub_le (M : Matrix σ τ R) (p : MvPolynomial σ R) :
    totalDegree (linSub M p) ≤ p.totalDegree := by
  cases subsingleton_or_nontrivial R
  · simp [Subsingleton.elim p 0]
  have h (i : σ) : totalDegree (∑ j, C (M i j) * X j) ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)
  exact (totalDegree_bind₁_le h p).trans_eq (mul_one _)

end linSub

namespace ExtensionDatum
variable {k : Type} [Field k] {U : UltraDatum k} {G : Type} [Field G] [Algebra k G]
  (E : ExtensionDatum U G)

@[simp] theorem mk_red (g : G) :
    Ultrafield.mk (fun i => E.red i g) = E.incl g :=
  Ultrafield.mk_rep _

theorem box_mono {s t : Finset G} (h : s ⊆ t) (i : U.I) :
    E.box s i ≤ E.box t i :=
  Submodule.span_mono (Set.insert_subset_insert (Set.image_mono h))

theorem one_le_box (s : Finset G) (i : U.I) :
    1 ≤ E.box s i :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

theorem red_mem_box {s : Finset G} (i : U.I) {g : G} (hg : g ∈ s) :
    E.red i g ∈ E.box s i :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hg))

theorem box_pow_mono {s t : Finset G} (h : s ⊆ t) (i : U.I) {m n : ℕ} (hle : m ≤ n) :
    E.box s i ^ m ≤ E.box t i ^ n :=
  (pow_le_pow_left' (E.box_mono h i) _).trans (pow_le_pow_right' (E.one_le_box t i) hle)


variable {E} {A A' : Subalgebra k G} {T T' : U.I → ℕ} {S S' : ∀ i, Set (E.G' i)}

theorem CostAll.mono (h : E.CostAll A T S)
    (hA : A ≤ A') (hT : ∀ᶠ i in U.u, T i ≤ T' i)
    (hS : ∀ᶠ i in U.u, S' i ⊆ S i) : E.CostAll A' T' S' := by
  obtain ⟨s, hs, C, h⟩ := h
  refine ⟨s, hs.trans hA, C, ?_⟩
  filter_upwards [h, hT, hS] with i hi ht hs x hx
  exact E.box_pow_mono (show s ⊆ s from subset_rfl) _ (Nat.mul_le_mul_left _ ht) (hi x (hs hx))

theorem CostAll.subset (h : E.CostAll A T S)
    (hs : ∀ᶠ i in U.u, S' i ⊆ S i) : E.CostAll A T S' :=
  h.mono le_rfl (Eventually.of_forall fun _ => le_rfl) hs


/-- Finitely many cost bounds admit simultaneous witnesses, even at different scales. -/
theorem CostAll.uniform {J : Type*} [Finite J] {T : J → U.I → ℕ} {S : J → ∀ i, Set (E.G' i)}
    (h : ∀ j, E.CostAll A (T j) (S j)) :
    ∃ s : Finset G, ↑s ⊆ (A : Set G) ∧
      ∃ C : ℕ, ∀ᶠ i in U.u, ∀ j, ∀ x ∈ S j i, x ∈ E.box s i ^ (C * T j i) := by
  classical
  cases nonempty_fintype J
  choose s hs C h using h
  refine ⟨Finset.univ.biUnion s, ?_, Finset.univ.sup C, eventually_all.mpr fun j => ?_⟩
  · intro x hx
    obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact hs j hx
  · filter_upwards [h j] with i hi x hx
    apply E.box_pow_mono _ _ _ (hi x hx)
    · intro y hy; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
    · exact Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ _))


theorem CostAll.union (h : E.CostAll A T S) (h' : E.CostAll A T S') :
    E.CostAll A T (fun i => S i ∪ S' i) := by
  obtain ⟨s, hs, C, h⟩ := CostAll.uniform (J := Bool)
    (T := fun _ => T) (S := fun b => if b then S else S') (by rintro (_|_) <;> assumption)
  refine ⟨s, hs, C, ?_⟩
  filter_upwards [h] with i hi x hx
  exact hx.elim (hi true x) (hi false x)

theorem cost_mk_iff (x : ∀ i, E.G' i) :
    E.Cost A T (Ultrafield.mk x) ↔ E.CostAll A T (fun i => {x i}) := by
  constructor <;> intro h <;> refine CostAll.subset h ?_ <;>
    filter_upwards [Ultrafield.eventually_rep_mk U.u x] with i hi <;> simp [hi]

theorem cost_incl {g : G} (hg : g ∈ A) (h : ∀ᶠ i in U.u, 0 < T i) :
    E.Cost A T (E.incl g) := by
  rw [← E.mk_red g, cost_mk_iff]
  refine ⟨{g}, by simpa, 1, ?_⟩
  filter_upwards [h] with i hi
  rintro x (rfl : x = _)
  apply pow_le_pow_right' (E.one_le_box _ i) (show 1 ≤ 1 * T i by simpa)
  rw [pow_one]
  exact E.red_mem_box _ (by simp)

end ExtensionDatum
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
