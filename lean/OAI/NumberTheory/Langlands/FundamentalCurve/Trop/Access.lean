module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Valuative
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Normal

/-!
# Accessibility of tropical terms, finite products
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

namespace System

variable {ι : Type*} [Fintype ι]

def err (a b : ι → R) := 1 - ∑ i, b i * a i

variable (k) in
def withError (a b : ι → R) : System k R :=
  span k (insert (err a b) (Set.range a)) ((Set.finite_range _).insert _) (by
    rw [Ideal.eq_top_iff_one]
    nth_rw 1 [show (1 : R) = err a b + ∑ i, b i * a i from (sub_add_cancel ..).symm]
    exact Submodule.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))))

lemma map_withError {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (a b : ι → R) :
    (withError k a b).map f = withError k (f ∘ a) (f ∘ b) := by
  apply sub_injective
  rw [withError, sub_map, sub_span, Submodule.map_span, withError, sub_span,
    Set.image_insert_eq, Set.range_comp]
  simp [err]

lemma withError_zero : withError k (fun _ : ι => (0 : R)) (fun _ => 0) = 1 := by
  apply sub_injective
  rw [withError, sub_span, Submodule.span_insert]
  simp [err, Submodule.one_eq_span]

  rw [Submodule.span_le]
  rintro _ ⟨_, rfl⟩
  exact Submodule.zero_mem _

public lemma lift_support (X : System k R) :
    ∃ s : Set R, s.Finite ∧
      ∀ {S : Type} [CommRing S] [Algebra k S] (f : S →ₐ[k] R) (t : Set S), s ⊆ f '' t →
        ∃ Y, map f Y = X ∧
          ∀ {T : Type} [CommRing T] [Algebra k T] (g : S →ₐ[k] T),
            (∀ x ∈ t, g x = 0) → map g Y = 1 := by
  obtain ⟨n, a, ha⟩ := X.exists_fin
  have h : (1 : R) ∈ Ideal.span (Set.range a) := by rw [X.span_full ha]; trivial
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp h
  have he : err a b = 0 := sub_eq_zero.mpr hb.symm
  refine ⟨_, (Set.finite_range a).union (Set.finite_range b), ?_⟩
  intro S _ _ f t ht
  choose u hu e using fun i => ht (Or.inl (Set.mem_range_self i))
  choose v hv e' using fun i => ht (Or.inr (Set.mem_range_self i))
  refine ⟨withError k u v, ?_, ?_⟩
  · rw [map_withError, show f ∘ u = a from funext e, show f ∘ v = b from funext e']
    apply sub_injective
    rw [withError, sub_span, Submodule.span_insert, he, ha]
    simp
  · intro T _ _ g hg
    rw [map_withError,
      show g ∘ u = fun _ => 0 from funext fun i => hg _ (hu i),
      show g ∘ v = fun _ => 0 from funext fun i => hg _ (hv i),
      withError_zero]

end System


public lemma lift_support (D : Trop k R) :
    ∃ s : Set R, s.Finite ∧
      ∀ {S : Type} [CommRing S] [Algebra k S] (f : S →ₐ[k] R) (t : Set S), s ⊆ f '' t →
        ∃ E, map f E = D ∧
          ∀ {T : Type} [CommRing T] [Algebra k T] (g : S →ₐ[k] T),
            (∀ x ∈ t, g x = 0) → map g E = 0 := by
  obtain ⟨n, hn, X, Y, e⟩ := exists_scaled D
  obtain ⟨u, hu, hu'⟩ := X.lift_support
  obtain ⟨v, hv, hv'⟩ := Y.lift_support
  refine ⟨_, hu.union hv, ?_⟩
  intro S _ _ f t ht
  obtain ⟨A, rfl, hA⟩ := hu' f t (Set.subset_union_left.trans ht)
  obtain ⟨B, rfl, hB⟩ := hv' f t (Set.subset_union_right.trans ht)
  refine ⟨(n : ℚ)⁻¹ • (A.term - B.term), ?_, ?_⟩
  · rw [map_smul, map_sub, ← System.term_map, ← System.term_map, ← e,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]
  · intro T _ _ g hg
    rw [map_smul, map_sub, ← System.term_map, ← System.term_map, hA g hg, hB g hg,
      sub_self, smul_zero]

public theorem finite_supp (D : Trop k R) :
    ∃ s : Set R, s.Finite ∧ ∀ {S : Type} [CommRing S] [Algebra k S] (f : S →ₐ[k] R),
      s ⊆ Set.range f → ∃ E, map f E = D := by
  obtain ⟨s, hs, h⟩ := lift_support D
  refine ⟨s, hs, ?_⟩
  intro S _ _ f hf
  obtain ⟨E, he, -⟩ := h f Set.univ (by rwa [Set.image_univ])
  exact ⟨E, he⟩

public theorem map_surjective {S : Type} [CommRing S] [Algebra k S]
    {f : S →ₐ[k] R} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  intro D
  obtain ⟨s, -, h⟩ := finite_supp D
  exact h f fun x _ => hf x

variable {ι : Type*} [Finite ι] {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
variable (f : ∀ i, R →ₐ[k] S i)

public theorem map_joint_surj (hf : Function.Surjective (fun x i => f i x))
    (D : ∀ i, Trop k (S i)) : ∃ E, ∀ i, map (f i) E = D i := by
  classical
  let := Fintype.ofFinite ι
  have h (i : ι) : ∃ E, map (f i) E = D i ∧ ∀ j, j ≠ i → map (f j) E = 0 := by
    let t := {x | ∀ j, j ≠ i → f j x = 0}
    obtain ⟨s, -, hs⟩ := lift_support (D i)
    obtain ⟨E, he, he'⟩ := hs (f i) t fun x _ => by
      obtain ⟨y, hy⟩ := hf (Pi.single i x)
      exact ⟨y, fun j hji => (congrFun hy j).trans (Pi.single_eq_of_ne hji _),
        (congrFun hy i).trans (Pi.single_eq_same ..)⟩
    exact ⟨E, he, fun j hj => he' (f j) fun x hx => hx j hj⟩
  choose E he he' using h
  refine ⟨∑ i, E i, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i (fun j _ hji => he' j i hji.symm)
    (by simp), he]

omit [Finite ι] in
public lemma le_of_field_cover
    (h : ∀ t : Test k R, ∃ i, ∀ x, f i x = 0 → t.pt x = 0)
    (D E : Trop k R) (hle : ∀ i, map (f i) D ≤ map (f i) E) :
    D ≤ E := by
  refine le_iff.mpr fun t => ?_
  obtain ⟨i, hi⟩ := h t
  obtain ⟨s, hs, hs'⟩ := finite_comparison (hle i)
  let u : Test k t.F := { t with pt := .id k t.F }
  have := le_iff.mp (hs' t.F t.pt fun x hx => hi x (hs x hx)) u
  rw [eval_map, eval_map] at this
  exact this


public theorem le_of_joint (hf : Function.Injective (fun x i => f i x))
    {D E : Trop k R} (hle : ∀ i, map (f i) D ≤ map (f i) E) :
    D ≤ E := by
  let := Fintype.ofFinite ι
  refine le_of_field_cover f (fun t => ?_) D E hle
  by_contra! h
  choose x hx hx' using h
  have he : ∏ i, x i = 0 := by
    refine hf (funext fun i => ?_)
    change f i _ = f i _
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hx i)
  apply Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => hx' i)
  rw [← map_prod, he, map_zero]

public theorem eq_of_joint (hf : Function.Injective (fun x i => f i x))
    {D E : Trop k R} (he : ∀ i, map (f i) D = map (f i) E) :
    D = E :=
  le_antisymm (le_of_joint f hf fun i => (he i).le)
    (le_of_joint f hf fun i => (he i).ge)

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop

