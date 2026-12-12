module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.NegativeTwists
public import OAI.NumberTheory.ABC.Zero.Statement
import Mathlib.RingTheory.Nullstellensatz

/-! Passing the Witt high-index projection to arbitrary extension domains,
and then through the ultraproduct. -/

public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open scoped Classical

variable {I k : Type} [Field k]

private lemma project_extend [IsAlgClosed k] [Finite I] {p s : ℕ} [Fact p.Prime] [NeZero s]
    {f : WP I s k} {q : MvPolynomial I k} {N : ℕ}
    (h : ∀ z : I → W p s k, Low (wt p) N (shift z f) →
      eval (fun i => W.base (z i)) q = 0)
    {R : Type} [CommRing R] [IsDomain R] [Algebra k R] (z : I → W p s R)
    (hz : aeval (fun i => W.base (z i)) q ≠ 0) :
    ∃ a : I → W p s k, ∃ d : ℕ, d < N ∧ waeval z ((move f a).coeff d) ≠ 0 := by
  by_contra! he
  suffices rename (fun i => (i, 0)) q ∈ RingHom.ker (waeval z) by
    rw [RingHom.mem_ker, waeval, aeval_rename] at this
    exact hz this
  rw [← (RingHom.ker_isPrime _).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
  refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
  let y : I → W p s k := fun i => ⟨fun j => x (i, j)⟩
  rw [aeval_rename, aeval_eq_eval]
  apply h y
  refine low_of_move_eq_zero _ _ _ fun a d hd => ?_
  have : waeval y = (aeval x : WP I s k →ₐ[k] k) := by
    simp [waeval, y]
  rw [this]
  exact hx _ (RingHom.mem_ker.mpr (he a d hd))

private lemma descendRelation {G L H J : Type} [Field G] [Field L] [Field H]
    [Algebra k G] [Algebra k L] [Algebra L H] [Fintype J]
    (e : G →+* H)
    (he : ∀ x, e (algebraMap k G x) = algebraMap L H (algebraMap k L x))
    (he' : ∀ (β : Type) (y : β → G), LinearIndependent k y → LinearIndependent L (e ∘ y))
    (f : L →ₗ[k] k) (x : J → G) (c : J → L)
    (h : ∑ j, c j • e (x j) = 0) :
    ∑ j, f (c j) • x j = 0 := by
  let S := Submodule.span k (Set.range x)
  let : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range x)
  let b := Module.Free.chooseBasis k S
  let a j := b.repr ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hx j : x j = ∑ i, (a j i) • (b i : G) := by
    simpa only [map_sum, map_smul] using!
      congrArg S.subtype (b.sum_repr ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩).symm
  have hs (r : k) (x : G) : e (r • x) = algebraMap k L r • e x := by
    simp only [Algebra.smul_def, map_mul, he]
  simp_rw [hx, map_sum, hs, Finset.smul_sum, ← smul_assoc,
    smul_eq_mul, mul_comm (c _), ← Algebra.smul_def] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_smul] at h
  have hs' := he' _ _ (b.linearIndependent.map' S.subtype S.ker_subtype)
  have hs'' : ∀ i, ∑ j, a j i • c j = 0 :=
    Fintype.linearIndependent_iff.mp hs' (fun i => ∑ j, a j i • c j) h
  simp_rw [hx, Finset.smul_sum, ← smul_assoc, smul_eq_mul, mul_comm (f _),
    ← smul_eq_mul, ← map_smul f]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum f, hs'', map_zero, zero_smul]
  rw [Finset.sum_const_zero]

variable {U : UltraDatum k}

-- A bounded-degree ultraproduct exclusion polynomial has finitely many coefficients.
-- Contract along a linear functional nonzero on one of them; any relation it
-- tests persists under contraction by linear disjointness (descendRelation).

private lemma contractPoly [Finite I] {q : ∀ i, MvPolynomial I (U.k' i)} {d : ℕ}
    (h : ∀ᶠ i in U.u, q i ≠ 0 ∧ (q i).totalDegree ≤ d) :
    ∃ q₀ : MvPolynomial I k, q₀ ≠ 0 ∧
      ∀ (G : Type) [Field G] [Algebra k G] (E : ExtensionDatum U G),
        E.Independent → ∀ x : I → G, aeval x q₀ ≠ 0 →
          ∀ᶠ i in U.u, aeval (E.red i ∘ x) (q i) ≠ 0 := by
  let := U.incl.toAlgebra
  let M := (Finsupp.finite_of_degree_le (σ := I) d).toFinset
  have hrep : ∀ᶠ i in U.u, q i = ∑ j : M, monomial (j : I →₀ ℕ) (coeff j (q i)) := by
    filter_upwards [h] with i hi
    rw [← Finset.attach_eq_univ, Finset.sum_attach M (fun s => monomial s (coeff s (q i)))]
    exact (as_sum _).trans (Finset.sum_subset
      (fun s hs => Set.Finite.mem_toFinset _ |>.mpr <| (le_totalDegree hs).trans hi.2)
      (fun s _ hs => by simp [notMem_support_iff.mp hs]))
  let c (j : ↥M) := Ultrafield.mk (u := U.u) (fun i => coeff j (q i))
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! he
    simp only [c, Ultrafield.mk_eq_zero, ← eventually_all] at he
    obtain ⟨i, hi, hre, hzero⟩ := (h.and (hrep.and he)).exists
    exact hi.1 (by simpa [hzero] using hre)
  obtain ⟨f, hf⟩ : ∃ f : Ultrafield U.u U.k' →ₗ[k] k, f (c j) ≠ 0 := by
    let b := Module.Free.chooseBasis k (Ultrafield U.u U.k')
    by_contra! he
    exact hj <| b.repr.injective (by ext l; simpa only [map_zero, Finsupp.coe_zero,
      Pi.zero_apply, ← Module.Basis.coord_apply] using! he (b.coord l))
  refine ⟨∑ j : M, monomial (j : I →₀ ℕ) (f (c j)), ?_, ?_⟩
  · intro he
    apply hf
    simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using
      congrArg (coeff j.val) he
  intro G _ _ E hind x hx
  by_contra! hz
  apply hx
  let := (Ultrafield.map (u := U.u) (fun i => algebraMap (U.k' i) (E.G' i))).toAlgebra
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def]
  refine descendRelation (k := k) E.incl E.commutes hind f _ c ?_
  have he (i : I) : E.incl (x i) = Ultrafield.mk (fun j => E.red j (x i)) :=
    (Ultrafield.mk_rep _).symm
  simp only [Algebra.smul_def, c, RingHom.algebraMap_toAlgebra, Ultrafield.map_mk,
    Finsupp.prod, map_prod, map_pow, he]
  simp only [← map_pow, ← map_prod, ← map_mul, ← map_sum, Ultrafield.mk_eq_zero]
  filter_upwards [hz, hrep] with i hi hr
  rw [hr] at hi
  simpa only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply,
    map_sum, aeval_monomial, Finsupp.prod, Function.comp_apply] using hi

lemma evChoose {α : Type*} {β : α → Type*} [∀ i, Nonempty (β i)] {l : Filter α}
    {P : ∀ i, β i → Prop} (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

lemma exists_indexException (hproj : OAI.NumberTheory.ABC.Zero.Projection) [Fintype I]
    {m C : ℕ} {P : ∀ i, WP I (m+1) (U.k' i)}
    (hn : ∀ᶠ i in U.u, P i ≠ 0)
    (hd : ∀ᶠ i in U.u, Deg (wt (U.p i)) (↑(C * U.p i ^ m)) (P i)) :
    Nonempty (IndexException U m P) := by
  obtain ⟨q', hq⟩ := evChoose
    ((((U.large.eventually (hproj (m+1) I C)).and (hn.and hd))).mono
      fun i h => h.1 (P i) h.2.1 (by simpa using h.2.2))
  obtain ⟨q, hne, hav⟩ := contractPoly (hq.mono fun _ h => ⟨h.1, h.2.1⟩)
  refine ⟨⟨q, hne, q', fun E hind => hav _ E hind, ?_⟩⟩
  filter_upwards [hq] with i hi
  intro R _ _ _ z
  exact project_extend (fun z hz => hi.2.2 z (by simpa using hz)) z

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
