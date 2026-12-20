module

public import OAI.RingTheory.LogValuation.Abhyankar
public import OAI.RingTheory.LogValuation.RelativeRank
public import OAI.RingTheory.LogValuation.GradedMap
public import OAI.RingTheory.LogValuation.Localization
public import OAI.RingTheory.Grading.Regrading

/-!
# Abhyankar inequalities for extensions and comparisons

If a valuation extends to a larger domain, the increase in graded
transcendence degree is at most the relative transcendence degree.
Localization preserves graded transcendence degree, as do algebraic
extensions of faithfully valued domains.

For comparable valuations, agreement on the values of lifts of a graded
transcendence basis forces either equality or a strict increase in graded
transcendence degree. The lifts can be chosen in any subalgebra with the
given fraction field.
-/

@[expose] public section

open Function Set
open scoped nonZeroDivisors

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A B Γ ι : Type*} [CommRing A] [CommRing B]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation A Γ) (w : LogValuation B Γ)

private lemma nontrivial_of_logValuation (u : LogValuation A Γ) : Nontrivial A := by
  exact ⟨0, 1, fun e => by simpa using congrArg u e⟩

/-! ## Inequalities for extensions -/

section Extension

variable [Algebra A B] (h : ∀ a, w (algebraMap A B a) = v a)
include h

lemma faithfulSMul_of_faithful [v.Faithful] : FaithfulSMul A B := by
  rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro a ha
  rw [← v.eq_bot_iff, ← h, ha, w.map_zero]

lemma graded_principalSymbol_smul (a : A) (b : B) :
    letI := v.gradedAlgebra w h
    w.principalSymbol (a • b) = v.principalSymbol a • w.principalSymbol b := by
  let := v.gradedAlgebra w h
  change w.principalSymbol (a • b) = v.principalSymbol a • w.principalSymbol b
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, v.gradedAlgebra_algebraMap_principalSymbol w h]

lemma map_sum_eq_sup_relative {x : ι → B} (s : Finset ι) (c : ι → A) :
    letI := v.gradedAlgebra w h
    LinearIndependent v.AssociatedGraded (w.principalSymbol ∘ x) →
      w (∑ i ∈ s, c i • x i) = s.sup (fun i => w (c i • x i)) := by
  let := v.gradedAlgebra w h
  intro hx
  exact w.map_sum_eq_sup_of_linearIndependent hx fun i _ =>
    ⟨_, v.graded_principalSymbol_smul w h (c i) _⟩

section

variable [v.Faithful]

lemma linearIndependent_of_principalSymbol_relative {x : ι → B} :
    letI := v.gradedAlgebra w h
    LinearIndependent v.AssociatedGraded (w.principalSymbol ∘ x) → LinearIndependent A x := by
  let := v.gradedAlgebra w h
  intro hx
  rw [linearIndependent_iff']
  intro s c hs i hi
  have e := v.map_sum_eq_sup_relative w h s c hx
  rw [hs, w.map_zero] at e
  have hz := bot_unique (Finset.sup_le_iff.mp e.ge i hi)
  rw [Algebra.smul_def, w.map_mul, h, WithBot.add_eq_bot] at hz
  exact v.eq_bot_iff.mp (hz.resolve_right (w.principalSymbol_eq_zero.not.mp (hx.ne_zero i)))

lemma algebraicIndependent_of_principalSymbol_relative {x : ι → B} :
    letI := v.gradedAlgebra w h
    AlgebraicIndependent v.AssociatedGraded (w.principalSymbol ∘ x) → AlgebraicIndependent A x := by
  let := v.gradedAlgebra w h
  intro hx
  rw [algebraicIndependent_iff_linearIndependent_monomialProduct]
  refine v.linearIndependent_of_principalSymbol_relative w h ?_
  have e : w.principalSymbol ∘ monomialProduct x = monomialProduct (w.principalSymbol ∘ x) :=
    funext (map_monomialProduct w.principalSymbol x)
  rw [e]
  exact AlgebraicIndependent.linearIndependent_monomialProduct hx

lemma enatRank_graded_relative_le :
    letI := v.gradedAlgebra w h
    enatRank v.AssociatedGraded w.AssociatedGraded ≤ enatRank A B := by
  let := v.gradedAlgebra w h
  change enatRank v.AssociatedGraded w.AssociatedGraded ≤ _
  obtain ⟨s, hs, hc⟩ := exists_linearIndependent_enatRank_span_range v.AssociatedGraded w.principalSymbol
  rw [w.span_range_principalSymbol, enatRank_top] at hc
  have := nontrivial_of_logValuation v
  exact hc.ge.trans
    (LinearIndependent.card_le_enatRank (v.linearIndependent_of_principalSymbol_relative w h hs))

lemma enatTrdeg_graded_relative_le :
    letI := v.gradedAlgebra w h
    enatTrdeg v.AssociatedGraded w.AssociatedGraded ≤ enatTrdeg A B := by
  let := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  obtain ⟨s, hs⟩ := w.exists_isTranscendenceBasis_principalSymbol v.AssociatedGraded
  have := nontrivial_of_logValuation v
  exact (enatTrdeg_eq_card hs).le.trans
    (card_le_enatTrdeg (v.algebraicIndependent_of_principalSymbol_relative w h hs.1))

lemma isAlgebraic_graded [Algebra.IsAlgebraic A B] :
    letI := v.gradedAlgebra w h
    Algebra.IsAlgebraic v.AssociatedGraded w.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  enatTrdeg_eq_zero_iff.mp (bot_unique
    ((v.enatTrdeg_graded_relative_le w h).trans (enatTrdeg_eq_zero A B).le))

end

/-! ### Value groups -/

section Value

lemma regrade_valueGroup_base :
    letI := v.gradedAlgebra w h
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom).DegreeZeroScalars v.AssociatedGraded := by
  let := v.gradedAlgebra w h
  constructor
  intro z
  induction z using v.principalSymbol_induction with
  | principalSymbol x =>
    have e : v.valueGroup.mkQ.toAddMonoidHom (v.value x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (v.value_mem_valueGroup x)
    rw [← e]
    exact (v.gradedAlgebra_respects w h (v.hasDegree_principalSymbol x)).regrade _
  | add _ _ a b => rw [map_add]; exact a.add b

lemma relativeRationalRank_le_relative :
    letI := v.gradedAlgebra w h
    w.relativeRationalRank v.valueGroup ≤ enatTrdeg v.AssociatedGraded w.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  w.relativeRationalRank_le_enatTrdeg_graded v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _)

lemma relativeRationalRank_add_rationalRank :
    w.relativeRationalRank v.valueGroup + v.rationalRank = w.rationalRank :=
  w.relativeRationalRank_add_enatRank _ (v.valueGroup_le w h)

variable [v.Faithful]

lemma relativeRationalRank_le_enatTrdeg : w.relativeRationalRank v.valueGroup ≤ enatTrdeg A B :=
  (v.relativeRationalRank_le_relative w h).trans (v.enatTrdeg_graded_relative_le w h)

lemma rationalRank_le_add : w.rationalRank ≤ v.rationalRank + enatTrdeg A B := by
  rw [← v.relativeRationalRank_add_rationalRank w h, add_comm]
  exact add_le_add le_rfl (v.relativeRationalRank_le_enatTrdeg w h)

lemma encard_valueGroup_quotient_le :
    (range (v.valueGroup.mkQ ∘ w.value)).encard ≤ enatRank A B :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  (w.encard_mkQ_value_le v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _)).trans (v.enatRank_graded_relative_le w h)

lemma fg_valueGroup_extension (hfin : enatRank A B < ⊤) (hv : v.valueGroup.FG) :
    w.valueGroup.FG :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  w.fg_valueGroup_of_enatRank_lt_top v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _)
    ((v.enatRank_graded_relative_le w h).trans_lt hfin) hv (v.valueGroup_le w h)

variable [Algebra.IsAlgebraic A B]

lemma rationalRank_eq_of_isAlgebraic : w.rationalRank = v.rationalRank := by
  refine le_antisymm ?_ (v.rationalRank_mono w h)
  simpa only [enatTrdeg_eq_zero A B, add_zero] using v.rationalRank_le_add w h

lemma exists_nsmul_value_mem_valueGroup (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • w.value b ∈ v.valueGroup :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.regrade_valueGroup_base w h
  have := v.isAlgebraic_graded w h
  w.exists_nsmul_value_mem v.valueGroup v.AssociatedGraded
    (w.grading.regrade v.valueGroup.mkQ.toAddMonoidHom)
    (fun x => (w.hasDegree_principalSymbol x).regrade _) b

lemma rationalSpan_eq_of_isAlgebraic [Module ℚ Γ] : w.rationalSpan = v.rationalSpan :=
  le_antisymm (w.rationalSpan_le_iff.mpr fun b => v.mem_rationalSpan_iff.mpr
    (v.exists_nsmul_value_mem_valueGroup w h b)) (v.rationalSpan_le w h)

end Value

lemma valueGroup_of_isLocalization (S : Submonoid A) [IsLocalization S B] : w.valueGroup = v.valueGroup := by
  refine le_antisymm (w.valueGroup_le_iff.mpr fun b => ?_) (v.valueGroup_le w h)
  by_cases hb : w b = ⊥
  · simp [value, hb]
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj S b
  have hs : v s ≠ ⊥ := h s ▸ w.ne_bot_of_isUnit (IsLocalization.map_units B s)
  have he : v a = ↑(w.value b + v.value s) := by
    rw [← h, ← ha, w.map_mul, h, w.eq_value_of_ne_bot hb, v.eq_value_of_ne_bot hs,
      WithBot.coe_add]
  exact (v.valueGroup.add_mem_iff_left (v.value_mem_valueGroup s)).mp (v.mem_valueGroup_of_apply_eq he)

/-! ### Consequences for absolute transcendence degree -/

variable (k : Type*) [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
  [v.Trivial k] [w.Trivial k]

lemma enatTrdeg_graded_add_eq :
    letI := v.gradedAlgebra w h
    enatTrdeg k v.AssociatedGraded + enatTrdeg v.AssociatedGraded w.AssociatedGraded =
      enatTrdeg k w.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.gradedAlgebra_isScalarTower w h k
  enatTrdeg_add_eq k v.AssociatedGraded w.AssociatedGraded

lemma enatTrdeg_graded_mono : enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k w.AssociatedGraded := by
  rw [← v.enatTrdeg_graded_add_eq w h]
  exact le_self_add

lemma enatTrdeg_graded_le_add [v.Faithful] :
    enatTrdeg k w.AssociatedGraded ≤ enatTrdeg k v.AssociatedGraded + enatTrdeg A B := by
  rw [← v.enatTrdeg_graded_add_eq w h]
  exact add_le_add le_rfl (v.enatTrdeg_graded_relative_le w h)

lemma enatTrdeg_graded_eq_of_isAlgebraic [v.Faithful] [Algebra.IsAlgebraic A B] :
    enatTrdeg k w.AssociatedGraded = enatTrdeg k v.AssociatedGraded := by
  refine le_antisymm ?_ (v.enatTrdeg_graded_mono w h k)
  simpa only [enatTrdeg_eq_zero A B, add_zero] using v.enatTrdeg_graded_le_add w h k

lemma enatTrdeg_graded_of_isLocalization (S : Submonoid A) [IsLocalization S B] :
    enatTrdeg k w.AssociatedGraded = enatTrdeg k v.AssociatedGraded :=
  letI := v.gradedAlgebra w h
  have := v.gradedAlgebra_faithfulSMul w h
  have := v.gradedAlgebra_isScalarTower w h k
  have := v.isLocalization_gradedAlgebra w h S
  have := IsLocalization.isAlgebraic w.AssociatedGraded (S.map v.principalSymbol)
  enatTrdeg_eq_of_isAlgebraic k v.AssociatedGraded w.AssociatedGraded

lemma enatTrdeg_graded_of_isFractionRing [IsFractionRing A B] :
    enatTrdeg k w.AssociatedGraded = enatTrdeg k v.AssociatedGraded :=
  v.enatTrdeg_graded_of_isLocalization w h k A⁰

lemma isAbhyankar_iff_of_isLocalization [IsDomain A]
    (S : Submonoid A) [IsLocalization S B] (hS : S ≤ A⁰) :
    w.IsAbhyankar k ↔ v.IsAbhyankar k := by
  unfold IsAbhyankar
  rw [v.enatTrdeg_graded_of_isLocalization w h k S, enatTrdeg_of_isLocalization k A B S hS]

lemma isAbhyankar_iff_of_isFractionRing [IsDomain A] [IsFractionRing A B] :
    w.IsAbhyankar k ↔ v.IsAbhyankar k :=
  v.isAbhyankar_iff_of_isLocalization w h k A⁰ le_rfl

lemma isAbhyankar_iff_of_isAlgebraic
    [v.Faithful] [NoZeroDivisors B] [Algebra.IsAlgebraic A B] :
    w.IsAbhyankar k ↔ v.IsAbhyankar k := by
  have := v.faithfulSMul_of_faithful w h
  unfold IsAbhyankar
  rw [v.enatTrdeg_graded_eq_of_isAlgebraic w h, enatTrdeg_eq_of_isAlgebraic k A B]

lemma isAbhyankar_of_extension [v.Faithful] (hw : w.IsAbhyankar k)
    (hfin : enatTrdeg A B < ⊤) : v.IsAbhyankar k := by
  have := v.faithfulSMul_of_faithful w h
  have := nontrivial_of_logValuation v
  apply v.isAbhyankar_of_le
  rw [← ENat.add_le_add_iff_right hfin.ne]
  exact (enatTrdeg_add_le k A B).trans (hw.enatTrdeg_graded.ge.trans (v.enatTrdeg_graded_le_add w h k))

end Extension

/-! ## Comparison and markings

A bounded homomorphism induces a homomorphism on associated graded rings. If
finitely many symbols retain their values and are algebraically independent
after mapping, and their number reaches the transcendence degree of the source
graded ring, that homomorphism must be injective: thus the valuation pulls back
exactly. Apply especially to comparable valuations, on the ring itself or on
a subalgebra with the same fraction field.
-/

variable {k : Type*} [Field k] [Algebra k A] [Algebra k B]
  [v.Trivial k] [w.Trivial k] {x : ι → A}

section

variable (f : A →ₐ[k] B) (h : ∀ a, w (f a) ≤ v a)
  (he : ∀ i, w (f (x i)) = v (x i))
include h he

lemma gradedAlgHom_comp_principalSymbol :
    v.gradedAlgHom w f h ∘ v.principalSymbol ∘ x = w.principalSymbol ∘ f ∘ x :=
  funext fun i => v.gradedMap_principalSymbol w f.toRingHom h (he i)

lemma linearIndependent_principalSymbol_of_comp (hx : LinearIndependent k (w.principalSymbol ∘ f ∘ x)) :
    LinearIndependent k (v.principalSymbol ∘ x) := by
  rw [← v.gradedAlgHom_comp_principalSymbol w f h he] at hx
  exact .of_comp (v.gradedAlgHom w f h).toLinearMap hx

lemma algebraicIndependent_principalSymbol_of_comp (hx : AlgebraicIndependent k (w.principalSymbol ∘ f ∘ x)) :
    AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  rw [← v.gradedAlgHom_comp_principalSymbol w f h he] at hx
  exact hx.of_comp _

lemma comp_eq_of_independent_symbols [Finite ι]
    (hx : AlgebraicIndependent k (w.principalSymbol ∘ f ∘ x))
    (hc : enatTrdeg k v.AssociatedGraded ≤ ENat.card ι) :
    ∀ a, w (f a) = v a := by
  rw [← v.gradedAlgHom_comp_principalSymbol w f h he] at hx
  exact (v.gradedMap_injective_iff w f.toRingHom h).mp
    (injective_of_algebraicIndependent _ hx hc)

end

section

variable (f : A →ₐ[k] B) (h : ∀ a, w (f a) = v a)
include h

lemma linearIndependent_principalSymbol_comp :
    LinearIndependent k (w.principalSymbol ∘ f ∘ x) ↔ LinearIndependent k (v.principalSymbol ∘ x) := by
  refine ⟨v.linearIndependent_principalSymbol_of_comp w f (fun _ => (h _).le) (fun _ => h _), ?_⟩
  rw [← v.gradedAlgHom_comp_principalSymbol w f (fun _ => (h _).le) (fun _ => h _)]
  intro hx
  exact hx.map' (v.gradedAlgHom w f _).toLinearMap
    (LinearMap.ker_eq_bot.mpr (v.gradedMap_injective w f.toRingHom h))

lemma algebraicIndependent_principalSymbol_comp :
    AlgebraicIndependent k (w.principalSymbol ∘ f ∘ x) ↔ AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  refine ⟨v.algebraicIndependent_principalSymbol_of_comp w f (fun _ => (h _).le) (fun _ => h _), ?_⟩
  rw [← v.gradedAlgHom_comp_principalSymbol w f (fun _ => (h _).le) (fun _ => h _)]
  intro hx
  exact hx.map (v.gradedMap_injective w f.toRingHom h).injOn

lemma enatTrdeg_graded_le_of_comp :
    enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k w.AssociatedGraded :=
  enatTrdeg_le_of_injective (v.gradedAlgHom w f (fun _ => (h _).le))
    (v.gradedMap_injective w f.toRingHom h)

end

section

variable (u : LogValuation A Γ) [u.Trivial k] (hle : v ≤ u)
  (he : ∀ i, v (x i) = u (x i))
include hle he

lemma linearIndependent_principalSymbol_mono (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k (u.principalSymbol ∘ x) :=
  u.linearIndependent_principalSymbol_of_comp v (.id k A) hle he hx

lemma algebraicIndependent_principalSymbol_mono (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k (u.principalSymbol ∘ x) :=
  u.algebraicIndependent_principalSymbol_of_comp v (.id k A) hle he hx

lemma eq_of_independent_symbols [Finite ι] (hx : AlgebraicIndependent k (v.principalSymbol ∘ x))
    (hc : enatTrdeg k u.AssociatedGraded ≤ ENat.card ι) :
    v = u :=
  ext (u.comp_eq_of_independent_symbols v (.id k A) hle he hx hc)

lemma enatTrdeg_graded_lt_of_basis [Finite ι] (hx : IsTranscendenceBasis k (v.principalSymbol ∘ x)) (hne : v ≠ u) :
    enatTrdeg k v.AssociatedGraded < enatTrdeg k u.AssociatedGraded := by
  rw [enatTrdeg_eq_card hx]
  exact lt_of_not_ge fun hc => hne (v.eq_of_independent_symbols u hle he hx.1 hc)

end

/-- Agreement on finitely many values forces a strict increase of graded transcendence
degree for every strictly larger valuation. -/
lemma exists_finite_test_graded_trdeg (hfin : enatTrdeg k v.AssociatedGraded < ⊤) :
    ∃ s : Set A, s.Finite ∧
      ∀ (u : LogValuation A Γ) [u.Trivial k], v ≤ u → EqOn v u s → v ≠ u →
        enatTrdeg k v.AssociatedGraded < enatTrdeg k u.AssociatedGraded := by
  obtain ⟨x, hx⟩ := v.enatTrdeg_graded_eq_natCast_iff.mp (ENat.natCast_toNat hfin.ne).symm
  exact ⟨range x, finite_range _, fun u _ hle he =>
    v.enatTrdeg_graded_lt_of_basis u hle (fun i => he (mem_range_self i)) hx⟩

section

variable (S : Subalgebra k A)

lemma algebraicIndependent_principalSymbol_on (u : LogValuation A Γ) [u.Trivial k]
    (hle : ∀ a ∈ S, v a ≤ u a) (hm : ∀ i, x i ∈ S)
    (he : ∀ i, v (x i) = u (x i))
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k (u.principalSymbol ∘ x) :=
  let y (i : ι) : S := ⟨x i, hm i⟩
  let u' := u.comap (algebraMap S A)
  (u'.algebraicIndependent_principalSymbol_comp u S.val (fun _ => rfl) (x := y)).mpr
    (u'.algebraicIndependent_principalSymbol_of_comp v S.val (fun a => hle _ a.property) he hx)

variable [IsFractionRing S A]

lemma eq_of_independent_symbols_on (u : LogValuation A Γ) [u.Trivial k] [Finite ι]
    (hle : ∀ a ∈ S, v a ≤ u a) (hm : ∀ i, x i ∈ S)
    (he : ∀ i, v (x i) = u (x i))
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x))
    (hc : enatTrdeg k u.AssociatedGraded ≤ ENat.card ι) :
    v = u :=
  let u' := u.comap (algebraMap S A)
  fraction_ext S (u'.comp_eq_of_independent_symbols v S.val (x := fun i => ⟨x i, hm i⟩)
    (fun a => hle _ a.property) he hx ((u'.enatTrdeg_graded_mono u (fun _ => rfl) k).trans hc))

lemma exists_algebraicIndependent_principalSymbol_subalgebra {n : ℕ}
    (h : n ≤ enatTrdeg k v.AssociatedGraded) :
    ∃ x : Fin n → A, (∀ i, x i ∈ S) ∧ AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  let v' := v.comap (algebraMap S A)
  rw [v'.enatTrdeg_graded_of_isFractionRing v (fun _ => rfl)] at h
  obtain ⟨y, hy⟩ := v'.natCast_le_enatTrdeg_graded_iff.mp h
  exact ⟨_, fun i => (y i).property,
    (v'.algebraicIndependent_principalSymbol_comp v S.val (fun _ => rfl)).mpr hy⟩

/-- The finite test for strict increase of graded transcendence degree also works
when domination is assumed only on a subalgebra with the given fraction field. -/
lemma exists_finite_test_graded_trdeg_on (hfin : enatTrdeg k v.AssociatedGraded < ⊤) :
    ∃ s : Set A, s.Finite ∧ s ⊆ S ∧
      ∀ (u : LogValuation A Γ) [u.Trivial k], (∀ a ∈ S, v a ≤ u a) → EqOn v u s → v ≠ u →
        enatTrdeg k v.AssociatedGraded < enatTrdeg k u.AssociatedGraded := by
  obtain ⟨x, hm, hx⟩ := v.exists_algebraicIndependent_principalSymbol_subalgebra S
    (ENat.natCast_toNat hfin.ne).le
  refine ⟨_, finite_range x, range_subset_iff.mpr hm,
    fun u _ hle he hn => lt_of_not_ge fun hc => ?_⟩
  exact hn (v.eq_of_independent_symbols_on S u hle hm (fun i => he (mem_range_self i)) hx
    (by simpa [ENat.natCast_toNat hfin.ne]))

omit [v.Trivial k] in
lemma valueGroup_eq_span_subalgebra :
    v.valueGroup = Submodule.span ℤ (v.value '' (S : Set A)) := by
  rw [((v.comap (algebraMap S A)).valueGroup_of_isLocalization v (fun _ => rfl) S⁰)]
  change Submodule.span ℤ (range (v.value ∘ ((↑) : S → A))) = _
  rw [range_comp, Subtype.range_coe]

omit [v.Trivial k] in
lemma rationalSpan_eq_span_subalgebra [Module ℚ Γ] :
    v.rationalSpan = Submodule.span ℚ (v.value '' (S : Set A)) := by
  rw [← span_valueGroup, v.valueGroup_eq_span_subalgebra S]
  exact Submodule.span_span_of_tower _ _ _

end

end OAI.RingTheory.LogValuation
