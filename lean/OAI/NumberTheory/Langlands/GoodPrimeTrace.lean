module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Arithmetic trace bound at good primes
-/

public section

namespace OAI.NumberTheory.Langlands

theorem RootsOver.sum_in_field {k : Type} [Field k]
    {ι : AlgClosure ℚ →+* k} {E : IntermediateField ℚ (AlgClosure ℚ)}
    {s : Multiset k} (h : RootsOver ι E s) : ∃ x ∈ E, s.sum = ι x := by
  obtain ⟨u,hu,-⟩ := h ι (fun _ _ => rfl)
  have he : s.sum = ι u.sum := by rw [← hu,map_multiset_sum]
  refine ⟨u.sum, ?_, he⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro g hg
  let j := ι.comp g.toRingEquiv.toRingHom
  have hj (x : AlgClosure ℚ) (hx : x ∈ E) : j x = ι x := by
    change ι (g x) = ι x
    rw [(IntermediateField.mem_fixingSubgroup_iff ..).mp hg x hx]
  obtain ⟨u',hu',he'⟩ := h j hj
  have eq : u' = u := Multiset.map_injective ι.injective (hu'.trans hu.symm)
  subst u'
  apply ι.injective
  change j u.sum = ι u.sum
  rw [← he,map_multiset_sum,he']

private lemma bound_sum {k : Type} [Field k] [CharZero k] {r : ℝ} {s : Multiset k}
    (h : ∀ x ∈ s, AllNormLe x r) : AllNormLe s.sum (s.card * r) := by
  induction s using Multiset.induction with
  | empty => simpa using (hasAllNorm_zero (k := k)).le
  | cons a s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      add_comm _ (1:ℝ), add_mul, one_mul]
    exact (h a (by simp)).add (ih (fun x hx => h x (by simp [hx])))

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}

namespace FRep

lemma bound_aFrobTrace {v : FinPlace F} {r : ℝ}
    (h : ∀ x ∈ X.aFrobRoots v, AllNormLe x r) :
    AllNormLe (X.aFrobTrace v) (X.dim * r) := by
  rw [aFrobTrace, ← X.sum_roots, ← X.card_roots v.aFrob]
  exact bound_sum h

lemma integral_aFrobTrace {v : FinPlace F}
    (h : ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x) :
    IsIntegral ℤ (X.aFrobTrace v) := by
  rw [aFrobTrace, ← X.sum_roots]
  exact (integralClosure ℤ (QpBar p)).multiset_sum_mem h

lemma GoodWeight.growth {w : ℤ} (hw : X.GoodWeight w)
    (hi : ∀ᶠ v in degreeOne F, ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x) :
    X.TraceGrowth ((w : ℝ) / 2) 1 := by
  refine ⟨X.dim, by positivity, ?_⟩
  unfold GoodWeight at hw
  filter_upwards [hw.filter_mono degreeOne_le_cofinite, hi] with v hw hi
  rw [Nat.cast_one,one_mul]
  exact ⟨integral_aFrobTrace hi, bound_aFrobTrace (fun x hx => (hw x hx).le)⟩

lemma traceField_of_rootsOver {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)}
    (h : ∀ᶠ v in degreeOne F, RootsOver ι E (X.aFrobRoots v)) : X.TraceField ι E := by
  filter_upwards [h] with v hv
  rw [aFrobTrace, ← X.sum_roots]
  exact hv.sum_in_field

end FRep

namespace WeightMonodromy.GoodPrimeProperties

variable [PeriodRings] (h : GoodPrimeProperties X)
include h

lemma goodWeight {w : ℤ} (hw : X.arithWeight = w) : X.GoodWeight w := by
  simpa [FRep.GoodWeight, hw] using h.weight

lemma traceField (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ X.TraceField ι E := by
  obtain ⟨E,hf,hE⟩ := h.field ι
  exact ⟨E,hf,FRep.traceField_of_rootsOver (hE.filter_mono degreeOne_le_cofinite)⟩

lemma integralBound (he : X.Effective) (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), X.IntegralBound ι E ((X.arithWeight : ℝ) / 2) := by
  obtain ⟨E,hf,hE⟩ := h.traceField ι
  obtain ⟨w,hw⟩ := h.weight_nat he
  refine ⟨E,FRep.integralBound_iff.mpr ⟨hf,by rw [hw]; positivity,hE,?_⟩⟩
  have g := h.goodWeight (w := w) (by simpa using hw)
  simpa [hw] using g.growth ((h.integral he).filter_mono degreeOne_le_cofinite)

end WeightMonodromy.GoodPrimeProperties

end OAI.NumberTheory.Langlands
