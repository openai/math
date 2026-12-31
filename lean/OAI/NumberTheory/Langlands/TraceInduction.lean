module

public import OAI.NumberTheory.Langlands.FRep.TraceBasic
public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.Semisimple

/-!
# First-trace properties under induction
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.Filter

noncomputable section

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]

namespace FinPlace

variable (f : F →+* L) (v : FinPlace F)

lemma card_over_le : (v.over f).card ≤ f.degree := by
  let := f.toAlgebra
  change _ ≤ Module.finrank F L
  rw [← sum_ramIdx_mul_inertiaDeg L v]
  have hc : (v.over f).card ≤ Fintype.card {w : FinPlace L // w.restrict f = v} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun w => ⟨w, (mem_over ..).mp w.2⟩)
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  refine hc.trans ?_
  rw [← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => Nat.mul_pos (ramIdx_pos ..) (inertiaDeg_pos ..)

/-- Places above a fixed one with relative residue degree one. -/
def overOne := (v.over f).filter (fun w => w.inertiaDegOf f = 1)

variable {f v}

lemma q_of_mem_overOne {w} (h : w ∈ v.overOne f) : w.q = v.q := by
  obtain ⟨hw, he⟩ := Finset.mem_filter.mp h
  rw [← q_pow_inertiaDegOf ((mem_over ..).mp hw), he, pow_one]

variable (f) {P : FinPlace L → Prop}

lemma eventually_over (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ w ∈ v.over f, P w := by
  have h0 : {w | ¬ P w}.Finite := h
  refine (h0.image (fun w => w.restrict f)).subset ?_
  intro v (hv : ¬ ∀ w ∈ v.over f, P w)
  push Not at hv
  obtain ⟨w,hw,hp⟩ := hv
  exact ⟨w,hp,(mem_over ..).mp hw⟩

lemma eventually_overOne (h : ∀ᶠ w in degreeOne L, P w) :
    ∀ᶠ v in degreeOne F, ∀ w ∈ v.overOne f, P w := by
  rw [eventually_degreeOne_iff] at h ⊢
  filter_upwards [eventually_over f h] with v h hv w hw
  have hm := (Finset.mem_filter.mp hw).1
  apply h w hm
  rw [q_of_mem_overOne hw, hv, ← (mem_over ..).mp hm, p_restrict]

end FinPlace

namespace FRep

open Langlands.Extensions

variable [IndFrobAPI] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {X : FRep (QpBar p) (AbsGal L)} {ι : AlgClosure ℚ →+* QpBar p}
  {E : IntermediateField ℚ (AlgClosure ℚ)}

lemma TraceOK.galInd (h : X.TraceOK) (f : ClosureHom F L) : (X.galInd f).TraceOK :=
  ⟨(X.isContinuous_galInd_iff f f.finite).mpr h.isContinuous,
    h.finitelyRamified.galInd f,
    h.semisimple.ind _⟩

lemma eventually_aFrobTrace_galInd (hx : X.FinitelyRamified) (f : ClosureHom F L) :
    ∀ᶠ v in cofinite, (X.galInd f).aFrobTrace v =
      ∑ w ∈ v.overOne f.base, X.aFrobTrace w := by
  filter_upwards [hx.galInd f] with v hv
  exact X.aFrobTrace_galInd hv

lemma SameTrace.galInd {Y : FRep (QpBar p') (AbsGal L)}
    {ι' : AlgClosure ℚ →+* QpBar p'} (h : X.SameTrace ι Y ι')
    (hx : X.FinitelyRamified) (hy : Y.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).SameTrace ι (Y.galInd f) ι' := by
  unfold SameTrace
  filter_upwards [(eventually_aFrobTrace_galInd hx f).degreeOne,
    (eventually_aFrobTrace_galInd hy f).degreeOne, FinPlace.eventually_overOne f.base h]
    with v hv hv' h
  choose! t ht ht' using h
  refine ⟨∑ w ∈ v.overOne f.base, t w, ?_, ?_⟩
  · rw [map_sum,hv]
    exact Finset.sum_congr rfl ht
  · rw [map_sum,hv']
    exact Finset.sum_congr rfl ht'

lemma TraceField.galInd (h : X.TraceField ι E)
    (hx : X.FinitelyRamified) (f : ClosureHom F L) : (X.galInd f).TraceField ι E := by
  unfold TraceField
  filter_upwards [(eventually_aFrobTrace_galInd hx f).degreeOne,
    FinPlace.eventually_overOne f.base h] with v hv h
  choose! t ht ht' using h
  refine ⟨∑ w ∈ v.overOne f.base, t w, sum_mem ht, ?_⟩
  rw [map_sum,hv]
  exact Finset.sum_congr rfl ht'

variable {β : ℝ}

omit [IndFrobAPI] in
private lemma sum_bound {α : Type} (s : Finset α) {a : α → QpBar p} {r : ℝ}
    (h : ∀ i ∈ s, AllNormLe (a i) r) :
    AllNormLe (∑ i ∈ s, a i) (s.card * r) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasAllNorm_zero (k := QpBar p)).le
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_comm _ (1:ℝ),add_mul,one_mul]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma TraceGrowth.galInd {m : ℕ} (h : X.TraceGrowth β m)
    (hx : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).TraceGrowth β m := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨f.base.degree * C, by positivity, ?_⟩
  filter_upwards [(eventually_aFrobTrace_galInd hx f).degreeOne,
    FinPlace.eventually_overOne f.base h] with v hv h
  rw [hv]
  constructor
  · rw [Finset.mul_sum]
    exact (integralClosure ℤ (QpBar p)).sum_mem fun i hi => (h i hi).1
  · rw [mul_assoc]
    refine (sum_bound _ (r := C * (v.q : ℝ)^β) ?_).mono ?_
    · intro w hw
      rw [← FinPlace.q_of_mem_overOne hw]
      exact (h w hw).2
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (v.card_over_le _))

lemma IntegralBound.galInd (h : X.IntegralBound ι E β)
    (hx : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).IntegralBound ι E β :=
  integralBound_iff.mpr ⟨h.finite,h.nonneg,h.traceField.galInd hx f,h.growth.galInd hx f⟩

lemma ArithmeticBound.galInd (h : X.ArithmeticBound ι E β)
    (hx : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).ArithmeticBound ι E β := by
  obtain ⟨m,hm,hg⟩ := h.growth
  exact arithmeticBound_iff.mpr
    ⟨h.finite,h.nonneg,h.traceField.galInd hx f,m,hm,hg.galInd hx f⟩

lemma GoodWeight.galInd {w : ℤ} (h : X.GoodWeight w)
    (hx : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).GoodWeight w := by
  unfold GoodWeight
  filter_upwards [hx.galInd f, FinPlace.eventually_over f.base h] with v hv h z hz
  rw [X.aFrobRoots_galInd hv, Multiset.mem_sum] at hz
  obtain ⟨u, hu, hz⟩ := hz
  rw [Multiset.mem_expandRoots (u.inertiaDegOf_pos f.base)] at hz
  apply HasAllNorm.of_pow (u.inertiaDegOf_pos f.base) (by positivity)
  rw [Real.rpow_pow_comm (by positivity), ← Nat.cast_pow,
    FinPlace.q_pow_inertiaDegOf ((FinPlace.mem_over ..).mp hu)]
  exact h u hu _ hz

end FRep

end

end OAI.NumberTheory.Langlands
