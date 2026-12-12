module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.DenseDegree

/-!
# Presentations, graphs and contractions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

variable {σ τ K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {x : σ → A} {d n : ℕ}

theorem rel_le_comp (x : σ → A) (f : A →ₐ[K] B) :
    rel K x ≤ rel K (f ∘ x) := by
  intro p hp
  rw [mem_rel, Function.comp_def, ← comp_aeval_apply, mem_rel.mp hp, map_zero]

def universal (I : Ideal (MvPolynomial σ K)) : σ → (MvPolynomial σ K ⧸ I) :=
  Ideal.Quotient.mk I ∘ X

theorem aeval_universal (I : Ideal (MvPolynomial σ K)) :
    aeval (universal I) = Ideal.Quotient.mkₐ K I := by
  ext; rw [aeval_X]; rfl

theorem rel_universal (I : Ideal (MvPolynomial σ K)) :
    rel K (universal I) = I := by
  ext; rw [mem_rel, aeval_universal]; exact Ideal.Quotient.eq_zero_iff_mem

theorem test_rel (I : Ideal (MvPolynomial σ K)) (hi : I ≤ rel K x)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] (u : σ → R),
      I ≤ rel K u → rel K x ≤ rel K u) :
    rel K x = I := by
  refine le_antisymm ?_ hi
  rw [←rel_universal I]
  exact h _ _ (rel_universal I).ge

theorem rel_factor (surj : Function.Surjective (aeval (R := K) x)) {u : σ → B}
    (h : rel K x ≤ rel K u) : ∃ f : A →ₐ[K] B, ∀ i, f (x i) = u i := by
  refine ⟨(aeval x).liftOfSurjective surj (aeval u) h, fun i => ?_⟩
  simpa using (AlgHom.liftOfSurjective_apply (aeval x) surj (aeval u) h (X i))

theorem extend_rel (i : σ → τ) (s : Set (MvPolynomial τ K)) (y : τ → B)
    (hy : rel K x ≤ rel K (y ∘ i)) (hs : ∀ p ∈ s, aeval y p = 0)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] (u : τ → R),
      rel K x ≤ rel K (u ∘ i) → (∀ p ∈ s, aeval u p = 0) → rel K y ≤ rel K u) :
    rel K y = (rel K x).map (rename i) ⊔ Ideal.span s := by
  apply test_rel
  · rw [sup_le_iff, Ideal.map_le_iff_le_comap, comap_rel]
    exact ⟨hy, Ideal.span_le.mpr (fun _ hp => mem_rel.mpr (hs _ hp))⟩
  · intro R _ _ u hu
    rw [sup_le_iff, Ideal.map_le_iff_le_comap, comap_rel, Ideal.span_le] at hu
    exact h R u hu.1 (fun _ hp => mem_rel.mp (hu.2 hp))

theorem rel_graph (p : τ → MvPolynomial σ K) (y : τ → A)
    (h : ∀ j, aeval x (p j) = y j) :
    rel K (Sum.elim x y) = (rel K x).map (rename Sum.inl) ⊔
      Ideal.span (Set.range fun j => X (Sum.inr j) - rename Sum.inl (p j)) := by
  apply extend_rel
  · exact le_rfl
  · rintro _ ⟨j, rfl⟩
    rw [map_sub, aeval_X, aeval_rename]
    exact sub_eq_zero.mpr (h j).symm
  · intro R _ _ u hu he
    let f : σ ⊕ τ → MvPolynomial σ K := Sum.elim X p
    have ey : Sum.elim x y = fun i => aeval x (f i) := by
      ext (i | j)
      · simp [f]
      · exact (h j).symm
    have eu : u = fun i => aeval (u ∘ Sum.inl) (f i) := by
      ext (i | j)
      · simp [f]
      · have := he _ ⟨j, rfl⟩
        rwa [map_sub, aeval_X, aeval_rename, sub_eq_zero] at this
    rw [ey, eu]
    intro q hq
    rw [mem_rel, ← comp_aeval_apply] at hq ⊢
    exact mem_rel.mp (hu (mem_rel.mpr hq))

def cons {α : Type*} (a : α) (f : σ → α) : Option σ → α := fun i => i.elim a f

theorem clear_inv (p : MvPolynomial σ K) (q : MvPolynomial (Option σ) K) :
    ∃ r : MvPolynomial σ K, ∃ n : ℕ,
      ∀ (R : Type) [CommRing R] [Algebra K R] (x : σ → R) (a : R),
        a * aeval x p = 1 → aeval x r = aeval (cons a x) q * aeval x p ^ n := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add q t ih ih' =>
    obtain ⟨r, n, hr⟩ := ih
    obtain ⟨s, m, hs⟩ := ih'
    exact ⟨r*p^m + s*p^n, n+m, fun R _ _ x a h => by
      rw [map_add, map_mul, map_pow, map_mul, map_pow, map_add, hr R x a h, hs R x a h, pow_add]
      ring⟩
  | mul_X q i ih =>
    obtain ⟨r, n, hr⟩ := ih
    cases i with
    | some i => exact ⟨r * X i, n, fun R _ _ x a h => by
        simp only [map_mul, aeval_X, hr R x a h, cons, Option.elim]
        ring⟩
    | none => exact ⟨r, n+1, fun R _ _ x a h => by
        simp only [map_mul, aeval_X, hr R x a h, cons, Option.elim, pow_succ]
        rw [mul_mul_mul_comm _ a _ _, h, mul_one]⟩

theorem rel_inv (p : MvPolynomial σ K) (a : A) (ha : a * aeval x p = 1) :
    rel K (cons a x) = (rel K x).map (rename some) ⊔
      Ideal.span {X none * rename some p - 1} := by
  apply extend_rel
  · exact le_rfl
  · rintro _ rfl
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one]
    exact sub_eq_zero.mpr ha
  · intro R _ _ u hu he q hq
    have h := he _ rfl
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at h
    obtain ⟨r, n, hr⟩ := clear_inv p q
    have hz : aeval (u ∘ some) r = 0 := by
      apply mem_rel.mp; apply hu
      rw [mem_rel, hr A x a ha, mem_rel.mp hq, zero_mul]
    have eq : cons (u none) (u ∘ some) = u := by ext (_|_ ) <;> rfl
    rw [hr R _ _ h, eq] at hz
    apply mem_rel.mpr
    exact ((isUnit_iff_exists_inv.mpr ⟨_, (mul_comm ..).trans h⟩).pow n).mul_right_cancel
      (hz.trans (zero_mul _).symm)

theorem Generated.rename {I : Ideal (MvPolynomial σ K)} (hi : Generated I d) (f : σ → τ) :
    Generated (I.map (MvPolynomial.rename f)) d := by
  obtain ⟨s, rfl, hs⟩ := hi
  refine ⟨_, (Ideal.map_span ..).symm, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (totalDegree_rename_le ..).trans (hs p hp)

theorem Generated.sup {I J : Ideal (MvPolynomial σ K)}
    (hi : Generated I d) (hj : Generated J d) : Generated (I ⊔ J) d := by
  obtain ⟨s, rfl, hs⟩ := hi
  obtain ⟨t, rfl, ht⟩ := hj
  exact ⟨_, Ideal.span_union s t, fun p hp => Or.elim hp (hs p) (ht p)⟩

theorem Generated.inv {p : MvPolynomial σ K} (hp : p.totalDegree ≤ d)
    (hx : Generated (rel K x) d) {a} (ha : a * aeval x p = 1) :
    Generated (rel K (cons a x)) (d+1) := by
  rw [rel_inv p a ha]
  refine ((hx.rename some).mono le_self_add).sup ⟨_, rfl, ?_⟩
  rintro _ rfl
  refine (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ?_) (by simp))
  rw [totalDegree_X, add_comm]
  exact Nat.add_le_add_right ((totalDegree_rename_le ..).trans hp) _

theorem mem_productsLe {a : A} :
    a ∈ productsLe K x d ↔ ∃ p : MvPolynomial σ K, p.totalDegree ≤ d ∧ aeval x p = a := by
  rw [← map_restrict, Submodule.mem_map]
  simp [mem_restrictTotalDegree]

theorem productsLe_mono {r : ℕ} (h : d ≤ r) :
    productsLe K x d ≤ productsLe K x r := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_productsLe.mp ha
  exact mem_productsLe.mpr ⟨_, hp.trans h, rfl⟩

theorem Generated.graph (hx : Generated (rel K x) d)
    {y : τ → A} (hy : ∀ j, y j ∈ productsLe K x d) :
    Generated (rel K (Sum.elim x y)) (d+1) := by
  choose p deg eq using fun j => mem_productsLe.mp (hy j)
  rw [rel_graph p y eq]
  refine ((hx.rename Sum.inl).mono le_self_add).sup ⟨_, rfl, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine (totalDegree_sub ..).trans (max_le (by simp) ?_)
  exact (totalDegree_rename_le ..).trans ((deg j).trans le_self_add)

theorem Generated.image [Finite σ] [Finite τ] (hx : Generated (rel K x) d)
    {y : τ → A} (hy : ∀ j, y j ∈ productsLe K x d) (hn : Nat.card σ + Nat.card τ ≤ n) :
    Generated (rel K y) (Dense.basisCost n (d+1)) := by
  have h := (hx.graph hy).contract (n := n) (by rwa [Nat.card_sum]) _ Sum.inr_injective
  rw [comap_rel] at h
  exact h

section
variable [Fintype τ] (q : τ → MvPolynomial σ K)

def denomProd : MvPolynomial σ K := ∏ j, q j

open scoped Classical in
def fractionPoly (j : τ) (p : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  rename some (p * ∏ i ∈ Finset.univ.erase j, q i) * X none

theorem eval_fraction (a : A) (ha : a * aeval x (denomProd q) = 1)
    (j : τ) {p : MvPolynomial σ K} {b : A} (h : aeval x p = b * aeval x (q j)) :
    aeval (cons a x) (fractionPoly q j p) = b := by
  classical
  rw [fractionPoly, map_mul, aeval_rename, aeval_X]
  change aeval x (p * _) * a = _
  rw [map_mul, h, mul_assoc b, ←map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [mul_assoc, mul_comm _ a, ←denomProd, ha, mul_one]

theorem prod_degree (hq : ∀ j, (q j).totalDegree ≤ d) (s : Finset τ)
    (hn : Nat.card τ ≤ n) :
    (∏ j ∈ s, q j).totalDegree ≤ n*d := by
  refine (totalDegree_finsetProd ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun j _ => hq j)).trans ?_)
  rw [Nat.card_eq_fintype_card] at hn
  exact Nat.mul_le_mul_right d ((Finset.card_le_univ s).trans hn)
end

open _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Bound _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Dense

@[simp] theorem Bound.comp_apply (p q : Bound) (n : ℕ) : p.comp q n = p (q n) := rfl
@[simp] theorem Bound.arg_apply (n : ℕ) : arg n = n := rfl
@[simp] theorem Bound.const_apply (n m : ℕ) : const n m = n := rfl
@[simp] theorem Bound.one_apply (n : ℕ) : (1 : Bound) n = 1 := rfl
@[simp] theorem Bound.zero_apply (n : ℕ) : (0 : Bound) n = 0 := rfl
@[simp] theorem Bound.add_apply (p q : Bound) (n : ℕ) : (p+q) n = p n + q n := rfl
@[simp] theorem Bound.mul_apply (p q : Bound) (n : ℕ) : (p*q) n = p n * q n := rfl

theorem DenseBounds.of_hypotheses : DenseBounds where
  basis n := by
    obtain ⟨N, hN⟩ := (basisCost n).poly
    refine ⟨N, ?_⟩
    intro _ _ _ _ hn _ _ hi m
    exact (Dense.basis hn m hi).mono (hN _)
  contraction n := by
    obtain ⟨N, hN⟩ := (basisCost n).poly
    refine ⟨N, ?_⟩
    intro _ _ _ _ _ hn _ _ hi f hf
    exact (hi.contract hn f hf).mono (hN _)
  fractions n := by
    obtain ⟨N, hN⟩ := ((basisCost n).comp
      ((basisCost (n+1+n)).comp (arg + const n * arg + 1 + 1))).poly
    refine ⟨N, ?_⟩
    intro σ τ K L _ _ _ _ _ hn hn' x y d hx hy m
    cases nonempty_fintype τ
    choose p q dp dq ne he using hy
    let a := (aeval x (denomProd q))⁻¹
    have ha : a * aeval x (denomProd q) = 1 := by
      apply inv_mul_cancel₀
      rw [denomProd, map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => ne j)
    have h' : Generated (rel K (cons a x)) (d + n*d + 1) :=
      .inv ((prod_degree q dq _ hn').trans le_add_self) (hx.mono le_self_add) ha
    simp at hN
    refine (Dense.basis hn' m (h'.image (n := n+1+n) ?_ ?_)).mono (hN d)
    · intro j
      refine mem_productsLe.mpr ⟨fractionPoly q j (p j), ?_,
        eval_fraction q a ha j ((eq_div_iff (ne j)).mp (he j)).symm⟩
      exact (totalDegree_mul ..).trans (Nat.add_le_add
        ((totalDegree_rename_le ..).trans
          ((totalDegree_mul ..).trans (Nat.add_le_add (dp j) (prod_degree q dq _ hn'))))
        (totalDegree_X _).le)
    · rw [card_option]
      exact Nat.add_le_add (Nat.add_le_add_right hn _) hn'

structure Presented (K : Type) [Field K] [Algebra K A] (x : σ → A) (d : ℕ) : Prop where
  surj : Function.Surjective (aeval (R := K) x)
  gen : Generated (rel K x) d

theorem Presented.mono (h : Presented K x d) {r} (l : d ≤ r) : Presented K x r :=
  ⟨h.surj, h.gen.mono l⟩

theorem Generated.present {I : Ideal (MvPolynomial σ K)} (h : Generated I d) :
    Presented K (universal I) d :=
  ⟨by rw [aeval_universal]; apply Ideal.Quotient.mkₐ_surjective,
    by rwa [rel_universal]⟩

theorem Presented.quotient (h : Presented K x d) {s : Set A}
    (hs : s ⊆ productsLe K x d) :
    Presented K (Ideal.Quotient.mkₐ K (Ideal.span s) ∘ x) d := by
  let t := {p : MvPolynomial σ K | p.totalDegree ≤ d ∧ aeval x p ∈ s}
  have eq : aeval x '' t = s := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hp => hp.2)) ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_productsLe.mp (hs ha)
    exact ⟨p, ⟨hp, ha⟩, rfl⟩
  constructor
  · intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span s) b
    obtain ⟨p, rfl⟩ := h.surj a
    exact ⟨p, (comp_aeval_apply ..).symm⟩
  · have : rel K (Ideal.Quotient.mkₐ K (Ideal.span s) ∘ x) =
        (Ideal.span s).comap (aeval x) := by
      ext
      rw [mem_rel, Function.comp_def, ←comp_aeval_apply]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [this, ←eq, ←Ideal.map_span, Ideal.comap_map_of_surjective _ h.surj, sup_comm]
    exact h.gen.sup ⟨_, rfl, fun _ hp => hp.1⟩

def withVars (τ : Type) (x : σ → A) : σ ⊕ τ → MvPolynomial τ A :=
  Sum.elim (C ∘ x) X

theorem rel_withVars (surj : Function.Surjective (aeval (R := K) x)) (τ : Type) :
    rel K (withVars τ x) = (rel K x).map (rename Sum.inl) := by
  apply test_rel
  · rw [Ideal.map_le_iff_le_comap, comap_rel]
    exact rel_le_comp x (IsScalarTower.toAlgHom K A (MvPolynomial τ A))
  · intro R _ _ u hu
    rw [Ideal.map_le_iff_le_comap, comap_rel] at hu
    obtain ⟨f, hf⟩ := rel_factor surj hu
    let g := aevalTower f (u ∘ Sum.inr)
    have : g ∘ withVars τ x = u := by
      funext i
      cases i with
      | inl i => simpa [withVars, g] using hf i
      | inr j => simp [withVars, g]
    rw [←this]
    exact rel_le_comp _ g

theorem Presented.withVars (h : Presented K x d) (τ : Type) :
    Presented K (Groebner.withVars τ x) d := by
  constructor
  · intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨p, rfl⟩ := h.surj a
      refine ⟨rename Sum.inl p, ?_⟩
      rw [aeval_rename]
      exact (comp_aeval_apply x (IsScalarTower.toAlgHom K A (MvPolynomial τ A)) p).symm
    | add p q ih ih' =>
      obtain ⟨p, rfl⟩ := ih
      obtain ⟨q, rfl⟩ := ih'
      exact ⟨_, map_add _ p q⟩
    | mul_X p j ih =>
      obtain ⟨p, rfl⟩ := ih
      exact ⟨p*X (.inr j), by rw [map_mul, aeval_X]; rfl⟩
  · rw [rel_withVars h.surj]
    exact h.gen.rename _

theorem productsLe_transport (f : A →ₐ[K] B) {z : τ → B} (i : σ → τ)
    (h : ∀ j, z (i j) = f (x j)) {a : A} (ha : a ∈ productsLe K x d) :
    f a ∈ productsLe K z d := by
  obtain ⟨p, hp, rfl⟩ := mem_productsLe.mp ha
  refine mem_productsLe.mpr ⟨rename i p, (totalDegree_rename_le ..).trans hp, ?_⟩
  rw [aeval_rename, Function.comp_def, funext h, comp_aeval_apply]

theorem coord_mem (K : Type) [Field K] [Algebra K A] (x : σ → A) (i) :
    x i ∈ productsLe K x 1 :=
  mem_productsLe.mpr ⟨X i, (totalDegree_X _).le, aeval_X ..⟩

theorem productsLe_mul {r} {a b : A}
    (ha : a ∈ productsLe K x d) (hb : b ∈ productsLe K x r) :
    a*b ∈ productsLe K x (d+r) := by
  rw [productsLe, pow_add]
  exact Submodule.mul_mem_mul ha hb

theorem rel_comp_inj (f : A →ₐ[K] B) (hf : Function.Injective f) (x : σ → A) :
    rel K (f ∘ x) = rel K x := by
  ext; rw [mem_rel, mem_rel, Function.comp_def, ←comp_aeval_apply]
  exact map_eq_zero_iff f hf

theorem Presented.hrel [Finite σ] [Finite τ] (h : Presented K x d)
    {y : τ → A} (hy : ∀ j, y j ∈ productsLe K x d) (hn : Nat.card σ + Nat.card τ ≤ n) :
    Generated (Groebner.hrel K y) (basisCost (n+1) (d+2)) := by
  let z := fun j => C (y j) * X ()
  let f := ((uniqueAlgEquiv A Unit).restrictScalars K).toAlgHom
  have : f ∘ z = up ∘ y := by
    ext1 j
    simp only [Function.comp_apply, z, up, map_mul]
    simp [f]
  rw [Groebner.hrel, ←this, rel_comp_inj f (uniqueAlgEquiv A Unit).injective]
  refine ((h.withVars Unit).gen.mono (Nat.le_succ d)).image (fun j => ?_) ?_
  · exact productsLe_mul (productsLe_transport (z := Groebner.withVars Unit x)
      (IsScalarTower.toAlgHom K A _) Sum.inl (fun _ => rfl) (hy j))
      (coord_mem K _ (.inr ()))
  · rw [Nat.card_sum, show Nat.card Unit = 1 from Nat.card_unique]; omega

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
