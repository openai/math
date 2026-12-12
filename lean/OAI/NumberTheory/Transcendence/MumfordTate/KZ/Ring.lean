module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Subgraph
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SAMeasure
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral operations and the KZ ring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology

open MeasureTheory Geo

abbrev Space (n : ℕ) := Fin n → ℝ

variable {n m : ℕ}

/-! ## The presentation integrand as a total function -/

namespace Presentation
variable (p : Presentation n)

def total : Space n → ℝ := p.domain.indicator p.integrand

lemma sa_domain : SA ∅ (fun x => x ∈ p.domain) := by
  have h (q : MvPolynomial (Fin n) realAlg) :
      SA ∅ (fun x : Space n => MvPolynomial.aeval x q) :=
    SA.mv_aeval q SA.self fun _ => SA.real_closure _
  classical
  simp only [domain, mem_ofPred_eq, ← List.mem_toFinset]
  sadef

@[sadef] lemma sa_total : SA ∅ p.total := by
  have h (q : MvPolynomial (Fin n) realAlg) :
      SA ∅ (fun x : Space n => MvPolynomial.aeval x q) :=
    SA.mv_aeval q SA.self fun _ => SA.real_closure _
  have hp := p.sa_domain
  unfold total integrand
  sadef

variable [SA.QE]

lemma measurableSet : MeasurableSet p.domain := p.sa_domain.qf.measurableSet

lemma valid_total : p.Valid ↔ p.denominator ≠ 0 ∧ Integrable p.total :=
  and_congr_right fun _ => (integrable_indicator_iff p.measurableSet).symm

lemma integral_total : (∫ x, p.total x) = p.value :=
  integral_indicator p.measurableSet

end Presentation

lemma Presentation.denominator_ae {p : Presentation n} (hp : p.denominator ≠ 0) :
    ∀ᵐ x : Space n, MvPolynomial.aeval x p.denominator ≠ 0 :=
  SA.ae_eval₂_ne_zero (algebraMap realAlg ℝ).injective hp

/-- Integration of an arbitrary semialgebraic function is subsumed in
the original KZ notion (rational integrand). -/
theorem isRealPeriodIn_integral [SA.QE] {f : Space n → ℝ} (hf : SA ∅ f) (hi : Integrable f) :
    IsRealPeriodIn (n+1) (∫ x, f x) := by
  let e : Space (n+1) ≃ᵐ ℝ × Space n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : SA ∅ e :=
    (SA.self.app _).prod_mk (SA.pi fun _ => SA.self.app _)
  have h : SA ∅ (fun x => e x ∈ signedRegion f) := by
    simp only [signedRegion, mem_ofPred_eq, mem_Ioc]
    sadef
  exact isRealPeriodIn_signedRegion f hi
    (e.measurableSet_preimage.mp h.qf.measurableSet)
    (h.qf_empty _)

/-! ## Realizers by complex integrals -/

def splitCoords (n m : ℕ) : Space (n+m) ≃ᵐ Space n × Space m :=
  (MeasurableEquiv.arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi _)

lemma splitCoords_mp (n m : ℕ) : MeasurePreserving (splitCoords n m) :=
  (volume_measurePreserving_sumPiEquivProdPi _).comp
    (volume_preserving_arrowCongr' _ (MeasurableEquiv.refl _) (.id _))

def tensorF (f : Space n → ℂ) (g : Space m → ℂ) (x : Space (n+m)) : ℂ :=
  f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j))

open Classical in
def massF (n : ℕ) (x : Space n) : ℂ :=
  if ∀ i, x i ∈ Icc (0:ℝ) 1 then 1 else 0

def addF (f : Space n → ℂ) (g : Space m → ℂ) (x : Space (n+m)) : ℂ :=
  tensorF f (massF m) x + tensorF (massF n) g x

/-- An integrable function with given integral. -/
def Integrates (f : Space n → ℂ) (z : ℂ) : Prop :=
  Integrable f ∧ (∫ x, f x) = z

namespace Integrates

variable {f : Space n → ℂ} {g : Space m → ℂ} {z w : ℂ}

lemma neg (hf : Integrates f z) : Integrates (fun x => -f x) (-z) :=
  ⟨hf.1.neg, by rw [integral_neg, hf.2]⟩

lemma scale (a : ℂ) (hf : Integrates f z) : Integrates (fun x => a * f x) (a*z) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2]⟩

lemma tensor (hf : Integrates f z) (hg : Integrates g w) : Integrates (tensorF f g) (z*w) := by
  have h := splitCoords_mp n m
  have em := (splitCoords n m).measurableEmbedding
  refine ⟨(h.integrable_comp_emb em).mpr (hf.1.mul_prod hg.1), ?_⟩
  exact (h.integral_comp em (fun p => f p.1 * g p.2)).trans
    ((integral_prod_mul f g).trans (by rw [hf.2, hg.2]))

lemma mass (n) : Integrates (massF n) 1 := by
  let s : Set (Space n) := univ.pi (fun _ => Icc 0 1)
  have he : massF n = s.indicator (fun _ => 1) := by
    ext x
    classical
    rw [indicator_apply]
    simp only [massF, s, mem_univ_pi]
  have hc : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hv : volume s = 1 := by simp only [s, volume_pi, Measure.pi_pi]; simp
  rw [he]
  refine ⟨(integrable_indicator_iff hc.measurableSet).mpr
    (continuousOn_const.integrableOn_compact hc), ?_⟩
  rw [integral_indicator hc.measurableSet, setIntegral_const]
  simp [Measure.real, hv]

lemma scalar (a : ℂ) (n) : Integrates (fun x => a * massF n x) a :=
  by simpa only [mul_one] using (mass n).scale a

lemma add (hf : Integrates f z) (hg : Integrates g w) : Integrates (addF f g) (z+w) := by
  have h := hf.tensor (mass m)
  have h' := (mass n).tensor hg
  exact ⟨h.1.add h'.1, (integral_add h.1 h'.1).trans (by rw [h.2, h'.2, mul_one, one_mul])⟩

lemma real {f : Space n → ℝ} (hf : Integrable f) :
    Integrates (fun x => (f x : ℂ)) (∫ x, f x : ℝ) :=
  ⟨hf.ofReal, integral_complex_ofReal⟩

end Integrates

@[sadef] lemma mass_sa (n) : SA ∅ (massF n) := by
  classical
  unfold massF
  simp only [mem_Icc]
  sadef

variable {z : ℂ}

lemma IsRealPeriod.mem {x : ℝ} (hx : IsRealPeriod x) : (x : ℂ) ∈ periodRing :=
  Algebra.subset_adjoin ⟨_, hx, rfl⟩

lemma mem_complex_I : Complex.I ∈ periodRing := by
  have hi : IsAlgebraic ℚ Complex.I :=
    .of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  exact periodRing.algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr hi⟩

lemma mem_periodRing (hr : IsRealPeriod z.re) (hi : IsRealPeriod z.im) : z ∈ periodRing := by
  rw [← Complex.re_add_im z]
  exact add_mem hr.mem (mul_mem hi.mem mem_complex_I)

variable [SA.QE]

theorem exists_integrates (hz : z ∈ periodRing) :
    ∃ (n : ℕ) (f : Space n → ℂ), SA ∅ f ∧ Integrates f z := by
  unfold periodRing at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨_, ⟨n, p, hp, rfl⟩, rfl⟩ := hz
    rw [← p.integral_total]
    exact ⟨_, _, p.sa_total.ofReal, Integrates.real (p.valid_total.mp hp).2⟩
  | algebraMap z =>
    have h : SA.Const ∅ (algebraMap qbar ℂ z) :=
      SA.complex_alg (mem_algebraicClosure_iff.mp z.property)
    exact ⟨_, _, (SA.const h).mul (mass_sa 0), Integrates.scalar _ _⟩
  | add _ _ _ _ ih ij =>
    obtain ⟨n, f, hf, hi⟩ := ih
    obtain ⟨m, g, hg, hj⟩ := ij
    exact ⟨_, _, by unfold addF tensorF; sadef, hi.add hj⟩
  | mul _ _ _ _ ih ij =>
    obtain ⟨n, f, hf, hi⟩ := ih
    obtain ⟨m, g, hg, hj⟩ := ij
    exact ⟨_, _, by unfold tensorF; sadef, hi.tensor hj⟩

theorem Integrates.parts {f : Space n → ℂ} (h : Integrates f z) (hf : SA ∅ f) :
    IsRealPeriod z.re ∧ IsRealPeriod z.im := by
  have hr : (∫ x, (f x).re) = z.re := by rw [← h.2]; exact integral_re h.1
  have hi : (∫ x, (f x).im) = z.im := by rw [← h.2]; exact integral_im h.1
  rw [← hr, ← hi]
  exact ⟨⟨_, isRealPeriodIn_integral hf.re h.1.re⟩, ⟨_, isRealPeriodIn_integral hf.im h.1.im⟩⟩

theorem Integrates.mem {f : Space n → ℂ} (h : Integrates f z) (hf : SA ∅ f) :
    z ∈ periodRing :=
  (h.parts hf).elim mem_periodRing

theorem integral_mem_periodRing {f : Space n → ℂ} (hf : SA ∅ f) (hi : Integrable f) :
    (∫ x, f x) ∈ periodRing :=
  Integrates.mem ⟨hi, rfl⟩ hf

theorem mem_periodRing_iff :
    z ∈ periodRing ↔ IsRealPeriod z.re ∧ IsRealPeriod z.im :=
  ⟨fun hz => by
    obtain ⟨_, _, hf, h⟩ := exists_integrates hz
    exact h.parts hf,
    fun h => mem_periodRing h.1 h.2⟩

theorem assemblyStepRingDescription : RingDescription := fun _ => mem_periodRing_iff

omit [SA.QE]

theorem mem_periodField_iff :
    z ∈ periodField ↔ ∃ x ∈ periodRing, ∃ y ∈ periodRing, z = x/y := by
  rw [periodField, IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq]

theorem to_periodField (h : z ∈ periodRing) : z ∈ periodField :=
  IntermediateField.subset_adjoin _ _ h

end OAI.NumberTheory.Transcendence.KZ
