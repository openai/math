module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.FieldTheory.LinearDisjoint

import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # Algebraic disjointness and linear disjointness

Characterization via differentials and relative change-of-base calculus.
In characteristic zero over an algebraically closed base this agrees with
linear disjointness.
-/

@[expose] public section
noncomputable section

universe u

namespace IntermediateField

open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

/-- Algebraic disjointness of two subfields over the base field. -/
def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x

theorem AlgebraicDisjoint.ai (h : A.AlgebraicDisjoint B) (ha : AlgebraicIndependent F a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent B a :=
  (h ha.coe_range (by rintro ⟨_, i, rfl⟩; exact hm i)).comp (Set.rangeFactorization a)
    (fun _ _ e => ha.injective (congrArg Subtype.val e))

theorem AlgebraicDisjoint.mono (h : A.AlgebraicDisjoint B) (hK : K ≤ A) (hL : L ≤ B) :
    K.AlgebraicDisjoint L :=
  fun _ _ ha hm => (h ha (fun i => hK (hm i))).mono_base hL

theorem LinearDisjoint.li (h : A.LinearDisjoint B) (ha : LinearIndependent F a)
    (hm : ∀ i, a i ∈ A) : LinearIndependent B a :=
  h.linearIndependent_left (a := fun i => ⟨_, hm i⟩)
    (LinearIndependent.of_comp A.val.toLinearMap ha)

open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)

theorem LinearDisjoint.algebraicDisjoint (h : A.LinearDisjoint B) : A.AlgebraicDisjoint B := by
  intro I x hx hm
  rw [ai_iff_li_monomials] at hx ⊢
  refine h.li hx fun m => ?_
  exact prod_mem fun i _ => pow_mem (hm i) _

/-! ## Differential criterion -/

section

variable [CharZero E]

theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩

namespace AlgebraicDisjoint

theorem symm (h : A.AlgebraicDisjoint B) : B.AlgebraicDisjoint A :=
  algebraicDisjoint_iff.mpr (algebraicDisjoint_iff.mp h).symm

theorem acl (h : A.AlgebraicDisjoint B) : A.acl.AlgebraicDisjoint B.acl := by
  simpa only [algebraicDisjoint_iff, dSpan_acl] using h

theorem of_ai (ha : AlgebraicIndependent B a) (hs : A ≤ (adjoin F (range a)).acl) :
    A.AlgebraicDisjoint B :=
  algebraicDisjoint_iff.mpr ((ai_field_iff.mp ha).2.mono_left (dSpan_le_iff.mpr hs))

theorem of_ai_adjoin (ha : AlgebraicIndependent B a) :
    (IntermediateField.adjoin F (range a)).AlgebraicDisjoint B :=
  of_ai ha (le_acl _)

/-! ## Linear disjointness -/

theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩

/-- Coefficients of a normalized relation are algebraic. -/
theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]

theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))

theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j

theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2

theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _

end AlgebraicDisjoint

theorem linearDisjoint_iff_algPart :
    A.LinearDisjoint B ↔ A.AlgebraicDisjoint B ∧
      (A ⊓ algebraicClosure F E).LinearDisjoint ↥(B ⊓ algebraicClosure F E) :=
  ⟨fun h => ⟨h.algebraicDisjoint, h.of_le inf_le_left inf_le_left⟩, fun ⟨h, h'⟩ =>
    h.ld_of_ld_alg ((h.symm.mono inf_le_left le_rfl).ld_of_ld_alg h'.symm).symm⟩

theorem ad_iff_ld [IsAlgClosed F] : A.AlgebraicDisjoint B ↔ A.LinearDisjoint B :=
  ⟨AlgebraicDisjoint.linearDisjoint, LinearDisjoint.algebraicDisjoint⟩

theorem LinearDisjoint.acl [IsAlgClosed F] (h : A.LinearDisjoint B) :
    A.acl.LinearDisjoint B.acl :=
  h.algebraicDisjoint.acl.linearDisjoint

end

/-! ## Relative disjointness -/

/-- Type adjustment to see the compositum as an extension. -/
def supOver (K A : IntermediateField F E) : IntermediateField K E :=
  extendScalars (show K ≤ K ⊔ A from le_sup_left)

theorem supOver_eq (K A : IntermediateField F E) :
    supOver K A = adjoin K (A : Set E) := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ K.adjoinSet _
  rw [adjoinSet_coe]

theorem supOver_of_le (h : K ≤ A) : supOver K A = extendScalars h := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ A
  rw [sup_of_le_right h]

/-- Algebraic disjointness of `K ⊔ A` and `K ⊔ B` over `K`. -/
def RelAD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).AlgebraicDisjoint (supOver K B)

/-- Linear disjointness of `K ⊔ A` and `K ⊔ B` over `K`. -/
def RelLD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).LinearDisjoint (supOver K B)

theorem RelLD.symm (h : RelLD K A B) : RelLD K B A :=
  LinearDisjoint.symm h

theorem RelLD.li (h : RelLD K A B) (ha : LinearIndependent K a)
    (hm : ∀ i, a i ∈ K ⊔ A) : LinearIndependent ↥(K ⊔ B) a :=
  LinearDisjoint.li (B := supOver K B) h ha hm

theorem RelLD.ad (h : RelLD K A B) : RelAD K A B :=
  LinearDisjoint.algebraicDisjoint h

variable [CharZero E]

theorem RelAD.ld [IsAlgClosed K] (h : RelAD K A B) : RelLD K A B :=
  AlgebraicDisjoint.linearDisjoint h

theorem relAD_iff_dSpan :
    RelAD K A B ↔ Disjoint (dSpan K (A : Set E)) (dSpan K (B : Set E)) := by
  rw [RelAD, algebraicDisjoint_iff, supOver_eq, supOver_eq, dSpan_adjoin, dSpan_adjoin]

namespace RelAD

theorem symm (h : RelAD K A B) : RelAD K B A :=
  AlgebraicDisjoint.symm h

theorem ai' (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ (K ⊔ A).acl) : AlgebraicIndependent ↥(K ⊔ B) a := by
  change AlgebraicIndependent (supOver K B) _
  have h' := AlgebraicDisjoint.acl h
  apply ai_acl_iff.mp
  exact h'.ai ha hm

theorem ai (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent ↥(K ⊔ B) a :=
  h.ai' ha fun i => (le_sup_right.trans (le_acl _)) (hm i)

theorem of_ai (ha : AlgebraicIndependent ↥(K ⊔ B) a)
    (hm : A ≤ (K.adjoinSet (range a)).acl) : RelAD K A B := by
  change AlgebraicIndependent (supOver K B) _ at ha
  apply AlgebraicDisjoint.of_ai ha
  rw [supOver_eq]
  exact adjoin_le_iff.mpr hm

theorem mk (h : ∀ {I : Type u} {x : I → E}, AlgebraicIndependent K x →
    (∀ i, x i ∈ A) → AlgebraicIndependent ↥(K ⊔ B) x) : RelAD K A B := by
  obtain ⟨_, _, hi, hm, hs, _⟩ := exists_rel_basis K A
  exact of_ai (h hi hm) hs

/-- Shrink the right side or absorb any part of it into the base.
All inclusions may be up to algebraic closure. -/
theorem contract (h : RelAD K A B) (hK : K ≤ L.acl)
    (hB : L ⊔ C ≤ (K ⊔ B).acl) : RelAD L A C :=
  mk fun ha hm => (ai_acl_iff.mpr (h.ai ((ai_acl_iff.mpr ha).mono_base hK) hm)).mono_base hB

theorem mono_right (h : RelAD K A B) (hC : C ≤ (K ⊔ B).acl) : RelAD K A C :=
  h.contract K.le_acl (sup_le (le_sup_left.trans (le_acl _)) hC)

theorem mono' (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ (K ⊔ A).acl) (hB : B' ≤ (K ⊔ B).acl) : RelAD K A' B' :=
  ((h.mono_right hB).symm.mono_right hA).symm

theorem mono (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ A) (hB : B' ≤ B) : RelAD K A' B' :=
  h.mono' (hA.trans (le_sup_right.trans (le_acl _)))
    (hB.trans (le_sup_right.trans (le_acl _)))

theorem sup_iff : RelAD K A (B ⊔ C) ↔ RelAD K A B ∧ RelAD (K ⊔ B) A C := by
  refine ⟨fun h => ⟨h.mono le_rfl le_sup_left, h.contract ?_ ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · exact le_sup_left.trans (le_acl _)
  · rw [sup_assoc]; exact le_acl _
  · refine mk fun ha hm => ?_
    rw [← sup_assoc]
    exact h'.ai (h.ai ha hm) hm

theorem of_le (h : B ≤ K.acl) : RelAD K A B :=
  mk fun ha _ => (ai_acl_iff.mpr ha).mono_base (sup_le K.le_acl h)

theorem inf_le (h : RelAD K A B) : (K ⊔ A).acl ⊓ (K ⊔ B).acl ≤ K.acl := by
  rintro x ⟨hx, hx'⟩
  rw [mem_acl]
  by_contra hn
  have hx0 : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hn
  exact algebraicIndependent_unique_type_iff.mp (h.ai' hx0 (fun _ => hx)) (mem_acl.mp hx')

theorem degree (h : RelAD K A B) : (K ⊔ B).relDegree A = K.relDegree A := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he]
  exact relDegree_of_basis (h.ai hi hm)
    (fun i => (le_sup_right.trans (le_acl _)) (hm i))
    (hs.trans (acl_mono (adjoinSet_mono le_sup_left subset_rfl)))

theorem of_degree (h : K.relDegree A ≤ (K ⊔ B).relDegree A) (fin : K.relDegree A < ℵ₀) :
    RelAD K A B := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he] at fin h
  have := mk_lt_aleph0_iff.mp fin
  exact of_ai (ai_of_le_relDegree (h.trans (relDegree_le
    (hs.trans (acl_mono ((adjoinSet_mono le_sup_left subset_rfl).trans le_sup_right)))))) hs

end RelAD

theorem relAD_bot : RelAD ⊥ A B ↔ A.AlgebraicDisjoint B := by
  constructor
  · intro h I a ha hm
    rw [← bot_sup_eq B]
    exact h.ai (ai_bot.mpr ha) hm
  · intro h
    refine RelAD.mk fun ha hm => ?_
    rw [bot_sup_eq]
    exact h (ai_bot.mp ha) hm

theorem relAD_iSup {I : Type*} [Nonempty I] {B : I → IntermediateField F E}
    (hB : Directed (· ≤ ·) B) :
    RelAD K A (iSup B) ↔ ∀ i, RelAD K A (B i) := by
  refine ⟨fun h i => h.mono le_rfl (le_iSup ..), fun h => RelAD.mk fun ha hm => ?_⟩
  rw [sup_iSup, ai_iSup]
  · exact fun i => (h i).ai ha hm
  intro i j
  obtain ⟨k, hi, hj⟩ := hB i j
  exact ⟨k, sup_le_sup le_rfl hi, sup_le_sup le_rfl hj⟩

theorem relAD_map {E' : Type*} [Field E'] [Algebra F E'] (f : E →ₐ[F] E') :
    RelAD (K.map f) (A.map f) (B.map f) ↔ RelAD K A B := by
  have : CharZero E' := ⟨fun _ _ h =>
    (Nat.cast_injective (R := E)) (f.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  constructor
  · intro h
    refine RelAD.mk fun ha hm => (ai_map_iff f).mp ?_
    rw [map_sup]
    exact h.ai ((ai_map_iff f).mpr ha) fun i => ⟨_, hm i, rfl⟩
  · intro h
    apply RelAD.mk
    intro I a ha hm
    choose x hx he using hm
    have he' : f ∘ x = a := funext he
    subst a
    rw [← map_sup]
    exact (ai_map_iff f).mpr (h.ai ((ai_map_iff f).mp ha) hx)

end IntermediateField

/-! ## Persistence of polynomial relations -/

namespace MvPolynomial

theorem exists_basisExpansion {R S ι J : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (b : Module.Basis J R S) (p : MvPolynomial ι S) :
    ∃ (t : Finset J) (q : J → MvPolynomial ι R),
      p = ∑ j ∈ t, map (algebraMap R S) (q j) * C (b j) := by
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι S) :=
    (map (algebraMap R S)).toAlgebra
  let U := Submodule.span (MvPolynomial ι R)
    (Set.range (fun j => C (b j) : J → MvPolynomial ι S))
  have hp : p ∈ U := by
    induction p using induction_on with
    | C x =>
      have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, ← map_C]
        exact U.smul_mem (C r) hx
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      rw [mul_comm, ← map_X (algebraMap R S)]
      exact U.smul_mem (X i) hp
  obtain ⟨q, h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  exact ⟨q.support, q, h.symm⟩

end MvPolynomial

namespace IntermediateField

open MvPolynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : IntermediateField F E} {ι : Type*} {a : ι → E}

theorem LinearDisjoint.ker_aeval {L : Type*} [Field L] [Algebra F L] [Algebra L E]
    [IsScalarTower F L E] (h : A.LinearDisjoint L) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := L) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (algebraMap F L)) := by
  let b := Module.Free.chooseBasis F L
  have he (p : MvPolynomial ι F) : aeval a p ∈ A := by
    let x : ι → A := fun i => ⟨_, hm i⟩
    change aeval (algebraMap A E ∘ x) p ∈ A
    rw [aeval_algebraMap_apply]
    exact (aeval x p).2
  apply le_antisymm
  · intro p hp
    obtain ⟨t, q, rfl⟩ := exists_basisExpansion b p
    simp only [RingHom.mem_ker, map_sum, map_mul, aeval_map_algebraMap, aeval_C] at hp
    have hq := linearIndependent_iff'.mp (h.linearIndependent_right' b.linearIndependent) t
      (fun j => ⟨_, he (q j)⟩) hp
    refine sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact congrArg Subtype.val (hq j hj)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hp

theorem RelLD.ld {K B : IntermediateField F E} (h : RelLD K A B)
    {A' B' : IntermediateField K E} (hA : A' ≤ supOver K A) (hB : B' ≤ supOver K B) :
    A'.LinearDisjoint B' :=
  LinearDisjoint.of_le h hA hB

theorem RelLD.ker_aeval {K B : IntermediateField F E}
    (h : RelLD K A B) (hK : K ≤ B) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := B) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (inclusion hK).toRingHom) := by
  have hp := h.ld le_rfl (supOver_of_le hK).ge
  exact hp.ker_aeval (a := a) (fun i => (show A ≤ K ⊔ A from le_sup_right) (hm i))

end IntermediateField
