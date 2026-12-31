module

public import OAI.NumberTheory.Langlands.TraceInduction
public import OAI.NumberTheory.Langlands.SparseBasic
public import OAI.NumberTheory.Langlands.FRep.Recognized

/-!
# Sparse arithmetic bound under induction

The induced sample below consists of places for which every degree-one place above
is in the given sample. We take the product denominator.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.Filter Asymptotics

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
variable {S : Set (FinPlace L)} {u : ℕ → ℝ}

open Langlands.FinPlace

/-- Induce a sample along `f`. -/
def indSample (S : Set (FinPlace L)) (f : F →+* L) : Set (FinPlace F) :=
  {v | v.q = v.p.val ∧ ∀ w ∈ v.overOne f, w ∈ S}

lemma missingMass_indSample_le (S : Set (FinPlace L)) (f : F →+* L) (t R : ℝ) :
    missingMass (indSample S f) t R ≤ missingMass S t R := by
  classical
  rw [missingMass_eq_sum, missingMass_eq_sum]
  let W := missingWindow (indSample S f) t R
  have h (v : W) :
      ∃ w ∈ missingWindow S t R, w.restrict f = v ∧ w.q = v.val.q := by
    obtain ⟨hw, hd, hs⟩ := mem_missingWindow.mp v.property
    have : ¬ ∀ w ∈ v.val.overOne f, w ∈ S := fun h => hs ⟨hd, h⟩
    push Not at this
    obtain ⟨w, hm, hs'⟩ := this
    have eq := (mem_over ..).mp (Finset.mem_filter.mp hm).1
    have hq := q_of_mem_overOne hm
    refine ⟨w, mem_missingWindow.mpr ?_, eq, hq⟩
    rw [hq]
    exact ⟨hw, hd.trans (by rw [← eq, p_restrict]), hs'⟩
  choose g hg eq hq using h
  calc
    _ = ∑ w ∈ W.attach.image g, Real.log w.q / w.q := by
      have inj : Function.Injective g := fun x y h => Subtype.ext (by rw [← eq, ← eq, h])
      rw [Finset.sum_image inj.injOn, ← W.sum_attach]
      simp only [hq]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hw => by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw; exact hg v)
      (fun w _ _ => div_nonneg (Real.log_nonneg (by exact_mod_cast w.one_lt_q.le)) (by positivity))

lemma SampleSet.ind (h : SampleSet S u) (f : F →+* L) : SampleSet (indSample S f) u :=
  ⟨fun _ hv => hv.1, h.tendsto, fun R hR =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.missing R hR)
      (fun _ => missingMass_nonneg ..) (fun _ => missingMass_indSample_le ..)⟩

lemma card_overOne_le (v : FinPlace F) (f : F →+* L) : (v.overOne f).card ≤ f.degree :=
  (Finset.card_filter_le ..).trans (v.card_over_le f)

lemma isLittleO_log_indSample {m : FinPlace L → ℕ} (hm : ∀ w ∈ S, 0 < m w)
    (h : (fun w => Real.log (m w)) =o[cofinite ⊓ 𝓟 S] (fun w => Real.log w.q))
    (f : F →+* L) :
    (fun v => Real.log ((∏ w ∈ v.overOne f, m w : ℕ) : ℝ)) =o[cofinite ⊓ 𝓟 (indSample S f)]
      (fun v => Real.log v.q) := by
  rw [isLittleO_iff] at h ⊢
  intro c hc
  have hd : (0:ℝ) < f.degree := by
    let := f.toAlgebra
    exact_mod_cast (show 0 < Module.finrank F L from Module.finrank_pos)
  have ev := eventually_over f (eventually_inf_principal.mp (h (div_pos hc hd)))
  rw [eventually_inf_principal]
  filter_upwards [ev] with v hev hv
  rw [Nat.cast_prod, Real.log_prod (fun w hw => by exact_mod_cast (hm w (hv.2 w hw)).ne')]
  calc
    _ ≤ (v.overOne f).card * (c / f.degree * ‖Real.log v.q‖) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply norm_sum_le_of_le
      intro w hw
      rw [← q_of_mem_overOne hw]
      exact hev w (Finset.mem_filter.mp hw).1 (hv.2 w hw)
    _ ≤ f.degree * (c / f.degree * ‖Real.log v.q‖) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_overOne_le ..) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hd.ne']

private lemma integral_of_dvd {x : AlgClosure ℚ} {m n : ℕ} (h : IsIntegral ℤ (m * x)) (d : m ∣ n) :
    IsIntegral ℤ (n * x) := by
  obtain ⟨k, rfl⟩ := d
  rw [mul_comm m, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast _).mul h

namespace FRep

open Langlands.Extensions

variable [IndFrobAPI] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal L)} {ι : AlgClosure ℚ →+* QpBar p}
  {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}


lemma SparseArithmeticBound.galInd (h : X.SparseArithmeticBound ι E β)
    (hx : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).SparseArithmeticBound ι E β := by
  obtain ⟨S, u, hs, hu, hg, m, hm, C, hC, hb⟩ := h.bound
  refine .of_eventually h.finite h.nonneg (hs.ind f.base) hu hg _
    (isLittleO_log_indSample (fun w hw => (hb w hw).1) hm _) (mul_nonneg
      (Nat.cast_nonneg f.base.degree) hC) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_aFrobTrace_galInd hx f] with v ht hv
  constructor
  · exact Finset.prod_pos (fun w hw => (hb w (hv.2 w hw)).1)
  choose! t htE heq hi hnorm using fun w hw => (hb w (hv.2 w hw)).2
  refine ⟨∑ w ∈ v.overOne f.base, t w, sum_mem htE, ?_, ?_, ?_⟩
  · rw [ht, map_sum]; exact Finset.sum_congr rfl heq
  · rw [Finset.mul_sum]
    exact (integralClosure ℤ (AlgClosure ℚ)).sum_mem (fun w hw =>
      integral_of_dvd (hi w hw) (Finset.dvd_prod_of_mem m hw))
  · rw [allNormLe_iff, mul_assoc]
    intro σ
    rw [map_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_overOne_le v f.base))
      (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply norm_sum_le_of_le
    intro w hw
    rw [← q_of_mem_overOne hw]
    exact allNormLe_iff.mp (hnorm w hw) σ

/-- Induction is good at big good primes. -/
lemma BigGoodPrime.galInd {q : ℕ} (h : X.BigGoodPrime q) (f : ClosureHom F L) :
    (X.galInd f).BigGoodPrime q := by
  intro v hv
  have hw (w : FinPlace L) (hw : w.restrict f.base = v) :
      v.absRamIdx = 1 ∧ w.ramIdxOf f.base = 1 ∧ X.UnramifiedAt w := by
    obtain ⟨he, hu⟩ := h w (by rw [← w.p_restrict f.base, hw, hv])
    obtain ⟨h₁, h₂⟩ := mul_eq_one.mp ((absRamIdx_mul_ramIdxOf hw).trans he)
    exact ⟨h₁, h₂, hu⟩
  obtain ⟨w, e⟩ := restrict_surjective f.base v
  exact ⟨(hw w e).1, X.unramifiedAt_galInd (fun w e => (hw w e).2.1)
    (fun w e => (hw w e).2.2)⟩

lemma BigGood.unramified_galInd {w : FinPlace L} (h : X.BigGood w) (f : ClosureHom F L) :
    (X.galInd f).UnramifiedAt (w.restrict f.base) :=
  (BigGoodPrime.galInd h f _ (by rw [p_restrict])).2

/-- Transfer a root bound from the induction. -/
lemma rootBound_of_galInd {f : ClosureHom F L} {v : FinPlace F}
    (hu : (X.galInd f).UnramifiedAt v)
    (h : ∀ x ∈ (X.galInd f).aFrobRoots v, IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ β))
    {w : FinPlace L} (hw : w.restrict f.base = v) :
    ∀ x ∈ X.aFrobRoots w, IsIntegral ℤ x ∧ AllNormLe x ((w.q : ℝ) ^ β) := by
  intro x hx
  have hd := w.inertiaDegOf_pos f.base
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hd
  rw [X.aFrobRoots_galInd hu] at h
  have hy := h y (Multiset.mem_sum.mpr
    ⟨_, (mem_over ..).mpr hw, (Multiset.mem_expandRoots hd).mpr hx⟩)
  rw [← q_pow_inertiaDegOf hw, Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
  exact ⟨hy.1.pow _, hy.2.pow _⟩

end FRep

end OAI.NumberTheory.Langlands
