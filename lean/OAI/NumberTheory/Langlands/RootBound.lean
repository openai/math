module

public import OAI.NumberTheory.Langlands.FRep.Recognized
public import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.RootsBase

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.Filter

section

variable {k : Type} [Field k]
variable {ι : AlgClosure ℚ →+* k} {E : IntermediateField ℚ (AlgClosure ℚ)}
variable {s : Multiset k}

lemma descent_of_embeddings {x : k}
    (h : ∀ j : AlgClosure ℚ →+* k, (∀ y ∈ E, j y = ι y) →
      ∃ y, x = ι y ∧ x = j y) : ∃ y ∈ E, x = ι y := by
  obtain ⟨y, rfl, _⟩ := h ι fun _ _ => rfl
  refine ⟨y, mem_of_fixed_emb ι fun j hj => ?_, rfl⟩
  obtain ⟨z, he, he'⟩ := h j hj
  obtain rfl := ι.injective he
  exact he'.symm

lemma RootsOver.sum (h : RootsOver ι E s) : ∃ x ∈ E, s.sum = ι x :=
  descent_of_embeddings fun j hj => (h j hj).sum

lemma RootsOver.prod (h : RootsOver ι E s) : ∃ x ∈ E, s.prod = ι x :=
  descent_of_embeddings fun j hj => (h j hj).prod

lemma AllNormLe.multiset_sum [CharZero k] {r : ℝ} (h : ∀ x ∈ s, AllNormLe x r) :
    AllNormLe s.sum (s.card * r) := by
  induction s using Multiset.induction with
  | empty => simpa using (hasAllNorm_zero (k := k)).le
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), add_mul, one_mul]
    exact (h a (by simp)).add (ih (fun x hx => h x (by simp [hx])))

lemma AllNormLe.multiset_prod [CharZero k] {r : ℝ} (h : ∀ x ∈ s, AllNormLe x r) :
    AllNormLe s.prod (r ^ s.card) := by
  induction s using Multiset.induction with
  | empty => simpa using (hasAllNorm_one (k := k)).le
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ' _ _]
    exact (h a (by simp)).mul (ih (fun x hx => h x (by simp [hx])))

end

namespace FRep

open Langlands

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable {v : FinPlace F}

lemma bound_aFrobTrace_of_roots {r : ℝ}
    (h : ∀ x ∈ X.aFrobRoots v, AllNormLe x r) :
    AllNormLe (X.aFrobTrace v) (X.dim * r) := by
  rw [aFrobTrace, ← X.sum_roots, ← X.card_roots v.aFrob]
  exact AllNormLe.multiset_sum h

lemma integral_aFrobTrace_of_roots
    (h : ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x) :
    IsIntegral ℤ (X.aFrobTrace v) := by
  rw [aFrobTrace, ← X.sum_roots]
  exact (integralClosure ℤ (QpBar p)).multiset_sum_mem h

lemma pair_aFrobTrace_of_roots (h : SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v)) :
    ∃ x, X.aFrobTrace v = ι x ∧ Y.aFrobTrace v = ι' x := by
  rw [aFrobTrace, aFrobTrace, ← X.sum_roots, ← Y.sum_roots]
  exact h.sum

lemma descent_aFrobTrace_of_roots (h : RootsOver ι E (X.aFrobRoots v)) :
    ∃ x ∈ E, X.aFrobTrace v = ι x := by
  rw [aFrobTrace, ← X.sum_roots]
  exact h.sum

lemma traceGrowth_of_roots (h : ∀ᶠ v in degreeOne F,
    ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ β)) :
    X.TraceGrowth β 1 := by
  refine ⟨X.dim, by positivity, ?_⟩
  filter_upwards [h] with v hv
  rw [Nat.cast_one, one_mul]
  exact ⟨integral_aFrobTrace_of_roots fun x hx => (hv x hx).1,
    bound_aFrobTrace_of_roots fun x hx => (hv x hx).2⟩

namespace RecognizedPair

lemma symm (h : X.RecognizedPair ι Y ι') : Y.RecognizedPair ι' X ι :=
  ⟨h.dim.symm, fun v h₁ h₂ => (h.jordan v h₂ h₁).symm⟩

lemma roots (h : X.RecognizedPair ι Y ι') (h₁ : X.BigGood v) (h₂ : Y.BigGood v) :
    SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v) :=
  (h.jordan v h₁ h₂).roots

lemma eventually_roots (h : X.RecognizedPair ι Y ι') (h₁ : X.FinitelyRamified)
    (h₂ : Y.FinitelyRamified) :
    ∀ᶠ v in cofinite, SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v) := by
  filter_upwards [h₁.eventually_bigGood, h₂.eventually_bigGood] with v hv hv'
  exact h.roots hv hv'

lemma sameTrace (h : X.RecognizedPair ι Y ι') (h₁ : X.FinitelyRamified) (h₂ : Y.FinitelyRamified) :
    X.SameTrace ι Y ι' :=
  (h.eventually_roots h₁ h₂).degreeOne.mono fun _ => pair_aFrobTrace_of_roots

end RecognizedPair

namespace Recognized

lemma roots (h : X.Recognized ι E β) (hv : X.BigGood v) : RootsOver ι E (X.aFrobRoots v) :=
  (h.jordan v hv).roots

lemma coeff (h : X.Recognized ι E β) (hv : X.BigGood v) (n : ℕ) :
    ∃ x ∈ E, IsIntegral ℤ x ∧ (X.charpoly v.aFrob).coeff n = ι x :=
  (h.roots hv).coeff_integral (X.charpoly_monic _) (IsAlgClosed.splits _) (h.integral v hv) _

lemma eventually_roots (h : X.Recognized ι E β) (hf : X.FinitelyRamified) :
    ∀ᶠ v in cofinite, RootsOver ι E (X.aFrobRoots v) :=
  hf.eventually_bigGood.mono fun _ => h.roots

lemma traceField (h : X.Recognized ι E β) (hf : X.FinitelyRamified) :
    X.TraceField ι E :=
  (h.eventually_roots hf).degreeOne.mono fun _ => descent_aFrobTrace_of_roots

lemma integralBound (h : X.Recognized ι E β) (hf : X.FinitelyRamified) :
    X.IntegralBound ι E β := by
  refine integralBound_iff.mpr ⟨h.finite, h.nonneg, h.traceField hf, traceGrowth_of_roots ?_⟩
  exact hf.eventually_bigGood.degreeOne.mono fun v hv x hx =>
    ⟨h.integral v hv x hx, h.bound v hv x hx⟩

lemma arithmeticBound (h : X.Recognized ι E β) (hf : X.FinitelyRamified) :
    X.ArithmeticBound ι E β :=
  (h.integralBound hf).arithmeticBound

lemma extend {E' : IntermediateField ℚ (AlgClosure ℚ)} [FiniteDimensional ℚ E']
    (h : X.Recognized ι E β) (he : E ≤ E') : X.Recognized ι E' β where
  finite := inferInstance
  nonneg := h.nonneg
  jordan v hv := (h.jordan v hv).mono he
  integral := h.integral
  bound := h.bound

lemma mono {β' : ℝ} (h : X.Recognized ι E β) (le : β ≤ β') : X.Recognized ι E β' where
  finite := h.finite
  nonneg := h.nonneg.trans le
  jordan := h.jordan
  integral := h.integral
  bound v hv x hx := (h.bound v hv x hx).mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast v.one_lt_q.le) le)

end Recognized

end FRep

end OAI.NumberTheory.Langlands
