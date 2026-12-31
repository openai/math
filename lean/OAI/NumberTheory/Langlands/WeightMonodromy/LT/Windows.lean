module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Pole.PoleAPI
public import OAI.NumberTheory.Langlands.TranslatesDefs
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Long windows for detecting poles
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open Langlands

open _root_.Filter Real

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Weighted omissions. Width arbitrarily large; window right endpoint
at most twice the left endpoint. `P ε v` typically expresses that a
denominator has size at most `q ^ ε` (or that a height has slope
at most `a+ε`). -/
def Windows (δ : ℝ) (P : ℝ → FinPlace F → Prop) : Prop :=
  ∀ ε, 0 < ε → ∀ A, ∃ t w S, A ≤ w ∧ 3*w ≤ t ∧ missingMass S t w ≤ δ * (2*w) ∧
    ∀ v ∈ S, v.q = v.p.val → |log v.q - t| ≤ w → P ε v

theorem cofinite_cut {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ T, ∀ v, T ≤ log v.q → P v := by
  obtain ⟨t, ht⟩ := ((mem_cofinite.mp h).image (fun v => log v.q)).bddAbove
  exact ⟨t+1, fun v hv => by
    by_contra hn
    have : log v.q ≤ t := ht ⟨v, hn, rfl⟩
    linarith⟩

theorem Windows.mp {δ : ℝ} {P Q : ℝ → FinPlace F → Prop}
    (h : Windows δ P)
    (subst : ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ᶠ v in degreeOne F, P η v → Q ε v) :
    Windows δ Q := by
  intro ε hε A
  obtain ⟨η, hη, k⟩ := subst ε hε
  obtain ⟨b, hb⟩ := cofinite_cut (eventually_degreeOne_iff.mp k)
  obtain ⟨t, w, S, hw, ht, hm, hp⟩ := h η hη (max A (b/2))
  rw [max_le_iff] at hw
  exact ⟨t, w, S, hw.1, ht, hm, fun v hv hd hq =>
    hb v (by linarith [(abs_le.mp hq).1]) hd (hp v hv hd hq)⟩

theorem Windows.of_sample {δ : ℝ} {P : ℝ → FinPlace F → Prop}
    {S u} (s : SampleSet S u) (hδ : 0 < δ)
    (good : ∀ ε, 0 < ε → ∀ᶠ v in cofinite ⊓ 𝓟 S, P ε v) :
    Windows δ P := by
  intro ε hε A
  obtain ⟨b, hb⟩ := cofinite_cut (eventually_inf_principal.mp (good ε hε))
  let w := max 1 A
  have wp : 0 < w := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨j, ht, hm⟩ := ((s.tendsto.eventually (eventually_ge_atTop (max (3*w) (b+w)))).and
    ((s.missing w wp).eventually (ge_mem_nhds (show 0 < δ * (2*w) by positivity)))).exists
  exact ⟨_, w, S, le_max_right .., (max_le_iff.mp ht).1, hm,
    fun v hv _ hq => hb v (by linarith [(max_le_iff.mp ht).2, (abs_le.mp hq).1]) hv⟩

/-- A priori first trace control at degree-one places. -/
def TraceBudget (X : FRep (QpBar p) (AbsGal F)) : Prop :=
  ∃ (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ)),
    FiniteDimensional ℚ E ∧ ∃ C : ℝ, ∀ᶠ v in degreeOne F,
      (∃ x ∈ E, X.aFrobTrace v = ι x) ∧
      weilHeight (X.aFrobTrace v) ≤ log v.q ^ C

theorem PolyHeight.traceBudget {X : FRep (QpBar p) (AbsGal ℚ)}
    (h : PolyHeight X.char) : TraceBudget X := by
  obtain ⟨ι, E, he, C, h⟩ := h
  exact ⟨ι, E, he, C, h.degreeOne⟩

/-- Column rank of the trace matrix: `translateSpan` uses columns
`h ↦ tr X(hg)` (same column family as with `h g⁻¹`). -/
noncomputable def traceWidth (X : FRep (QpBar p) (AbsGal F)) : ℕ :=
  Module.finrank (QpBar p) (translateSpan X.char)

/-- Denominator condition. -/
def LateTest (X : FRep (QpBar p) (AbsGal F)) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ δ * traceWidth X < 1 ∧
    Windows δ (fun ε v => ∃ m : ℕ, 0 < m ∧
      log m ≤ ε * log v.q ∧ IsIntegral ℤ (m * X.aFrobTrace v))

theorem LateTest.of_sample {X : FRep (QpBar p) (AbsGal F)}
    {S u} (s : SampleSet S u) (m : FinPlace F → ℕ)
    (clear : ∀ v ∈ S, 0 < m v ∧ IsIntegral ℤ (m v * X.aFrobTrace v))
    (small : (fun v => log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => log v.q)) :
    LateTest X := by
  have hδ : 0 < 1 / (traceWidth X + 1 : ℝ) := by positivity
  refine ⟨_, hδ.le, ?_, .of_sample s hδ (fun ε hε => ?_)⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [small.bound hε,
    mem_inf_of_right (mem_principal_self S),
    mem_inf_of_left (FinPlace.tendsto_q_cofinite.eventually (eventually_ge_atTop 1))]
    with v h hv hq
  refine ⟨_, (clear v hv).1, ?_, (clear v hv).2⟩
  have : 0 ≤ log v.q := log_nonneg (by exact_mod_cast (show 1 ≤ v.q from hq))
  simpa [abs_of_nonneg this] using (le_abs_self _).trans h

/-- Detection of poles from first traces.

Conclusion at every test place lying over an unramified rational
prime (unramifiedness includes the representation over that prime).
No a priori algebraicity hypothesis on the roots. -/
def Detection : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)),
    X.IsContinuous → X.FinitelyRamified → TraceBudget X → LateTest X →
    ∀ v : FinPlace F,
      (∀ w : FinPlace F, w.p = v.p → w.absRamIdx = 1 ∧ X.UnramifiedAt w) →
      ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x

theorem Detection.pole (d : Detection) : Pole := by
  intro p _ X hc hf _ hh S u s m clear small v hv
  refine d X hc hf hh.traceBudget (.of_sample s m clear small) v (fun w hw =>
    ⟨w.absRamIdx_rat, ?_⟩)
  rwa [FinPlace.p_injective hw]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
