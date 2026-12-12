module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Line
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.ChartCriterion

/-!
# Rational gauges

For horizontal sections and frame independence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Filter Matrix Polynomial
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {i : qbar →+* PadicAlgCl p}
  {D : qbar[X]}

namespace Eval

variable {k F F' : Type} [Field k] [Field F] [Field F']
  {D : k[X]} {σ : k →+* F} {z : F} {r : Loc D →+* F}

lemma comp (h : Eval D σ z r) (τ : F →+* F') :
    Eval D (τ.comp σ) (τ z) (τ.comp r) :=
  ⟨congrArg τ.comp h.1, by rw [RingHom.comp_apply, h.2]⟩

lemma extend {t : k} {r : Loc D →+* k}
    (h : Eval D (.id _) t r) (σ : k →+* F) :
    Eval D σ (σ t) (σ.comp r) := h.comp σ

lemma poly (h : Eval D σ z r) (a : k[X]) :
    r (Loc.pol D a) = a.eval₂ σ z := by
  rw [← RingHom.comp_apply, Loc.poly, h.1, h.2]
  rfl

lemma exists_iff : (∃ r, Eval D σ z r) ↔ D.eval₂ σ z ≠ 0 :=
  (Loc.points ..).symm.trans isUnit_iff_ne_zero

end Eval

lemma complex_eval (h : D.eval 1 ≠ 0) :
    ∃ c : (qbar →+* ℂ) → ℂ → Loc D →+* ℂ,
      ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Eval D σ z (c σ z) := by
  obtain ⟨r, _⟩ := Loc.value h
  let : Nonempty (Loc D →+* ℂ) := ⟨(algebraMap qbar ℂ).comp r⟩
  refine ⟨fun σ z => Classical.epsilon (Eval D σ z), fun σ => ?_⟩
  have hd : D ≠ 0 := by rintro rfl; simp at h
  filter_upwards [punctured_eval_ne hd σ] with z hz using
    Classical.epsilon_spec (Eval.exists_iff.mpr hz)

variable {v : Loc D →+* PadicAlgCl p} {c : (qbar →+* ℂ) → ℂ → Loc D →+* ℂ}

lemma fracVal_eval (hv : Eval D i 1 v)
    (hc : ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Eval D σ z (c σ z)) (x : Loc D) :
    FracVal i (v x) (fun σ z => c σ z x) := by
  have poly (a : qbar[X]) : FracVal i (v (Loc.pol D a)) (fun σ z => c σ z (Loc.pol D a)) := by
    rw [hv.poly]
    exact (FracVal.polynomial i a).congr fun σ => (hc σ).mono fun _ hz => (hz.poly a).symm
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (Submonoid.powers D) x
  have hu : IsUnit (Loc.pol D b) := IsLocalization.map_units _ b
  change x * Loc.pol D b = Loc.pol D a at e
  have eq {F : Type} [Field F] (r : Loc D →+* F) :
      r (Loc.pol D a) * (r (Loc.pol D b))⁻¹ = r x := by
    rw [← e, map_mul, mul_inv_cancel_right₀ (hu.map r).ne_zero]
  rw [← eq v]
  exact ((poly a).mul ((poly _).inv (hu.map v).ne_zero)).congr
    (fun _ => Eventually.of_forall fun _ => eq _)

lemma Fractions.mulVec {n m : Type} [Fintype n]
    (hv : Eval D i 1 v)
    (hc : ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), Eval D σ z (c σ z))
    (A : Matrix m n (Loc D)) {x g} (hx : Fractions i x g) :
    Fractions i (A.map v *ᵥ x) (fun σ z => A.map (c σ z) *ᵥ g σ z) :=
  fun j => FracVal.sum _ _ (fun k σ z => c σ z (A j k) * g σ z k)
    (fun k => (fracVal_eval hv hc _).mul (hx k))

lemma frames : FrameChanges := by
  intro n m _ _ _ _ p _ i D hd A B e
  obtain ⟨v, hv⟩ := Loc.value hd
  have hv' : Eval D i 1 (i.comp v) := by simpa using Eval.extend hv i
  obtain ⟨c, hc⟩ := complex_eval hd
  refine ⟨_, hv', fun σ z => A.map (c σ z), fun σ => (hc σ).mono fun _ h => ⟨_, h, rfl⟩,
    fun x g => ⟨Fractions.mulVec hv' hc A, fun hx => ?_⟩⟩
  simpa [-RingHom.coe_comp, ← Matrix.map_mul, e] using hx.mulVec hv' hc B

open Real Asymptotics in
private lemma logarithmic (D : ℕ → ℕ) (hd : ∀ l, 0 < D l) :
    (fun l => log (D l) / log 2) =O[atTop] (fun l => (l : ℝ) + 1) ↔
      ∃ C : ℕ, ∀ l, D l ≤ C ^ (l+1) := by
  have hp (l : ℕ) : 0 < (l : ℝ) + 1 := by positivity
  have pos : 0 < log 2 := by positivity
  have pd (l : ℕ) : 1 ≤ (D l : ℝ) := by exact_mod_cast hd l
  rw [isBigO_nat_atTop_iff (fun l e => ((hp l).ne' e).elim)]
  simp_rw [Real.norm_of_nonneg (div_nonneg (log_nonneg (pd _)) pos.le),
    Real.norm_of_nonneg (hp _).le, div_le_iff₀ pos]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨C, hC⟩ := exists_nat_gt (Real.exp (c * log 2))
    refine ⟨C, fun l => ?_⟩
    have h := exp_le_exp.mpr (hc l)
    rw [exp_log (lt_of_lt_of_le zero_lt_one (pd l)), mul_right_comm, mul_comm _ (_ + 1),
      ← Nat.cast_add_one, exp_nat_mul] at h
    exact_mod_cast h.trans (pow_le_pow_left₀ (exp_pos _).le hC.le _)
  · rintro ⟨C, hC⟩
    refine ⟨log C / log 2, fun l => ?_⟩
    rw [mul_right_comm, div_mul_cancel₀ _ pos.ne', mul_comm, ← Nat.cast_add_one,
      ← log_pow]
    exact log_le_log (lt_of_lt_of_le zero_lt_one (pd _)) (by exact_mod_cast hC l)

theorem Horizontality.of_hypotheses : Horizontality where
  law _ _ := Law.correct
  frames := GaussManin.frames
  identity := GaussManin.identity
  denominators a := by
    constructor
    · rintro ⟨C, h⟩
      choose d hd hC hi using h
      exact ⟨d, fun l => ⟨hd l, hi l⟩, (logarithmic d hd).mpr ⟨C, hC⟩⟩
    · rintro ⟨d, hi, h⟩
      obtain ⟨C, hC⟩ := (logarithmic d (fun l => (hi l).1)).mp h
      exact ⟨C, fun l => ⟨d l, (hi l).1, hC l, (hi l).2⟩⟩

/-! ## Map of packets -/

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {P : Pack n} {Q : Pack m}

lemma map_isGen (hd : D.eval 1 ≠ 0) (hv : Eval D i 1 v)
    (A : Matrix m n (Loc D))
    (hA : ∀ r : Loc D →+* ℂ,
      let σ := r.comp (Loc.c D)
      let z := r (coord D)
      ∃ B : Matrix m n ℚ,
        A.map r * (P σ z).val = (Q σ z).val * B.map (algebraMap ℚ ℂ))
    {x} (hx : IsGen i P x) :
    IsGen i Q (A.map v *ᵥ x) := by
  obtain ⟨c, hc⟩ := complex_eval hd
  rw [isGen_iff] at hx ⊢
  obtain ⟨g, hg, hx⟩ := hx
  refine ⟨_, fun σ => ?_, Fractions.mulVec hv hc A hx⟩
  filter_upwards [hc σ, hg σ] with z hz hz'
  obtain ⟨B, hB⟩ := hA (c σ z)
  rw [hz.1, hz.2] at hB
  exact RatSpan.mulVec hz' hB

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
