module

public import OAI.NumberTheory.Langlands.Twisted
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.MerBasic

/-!
# The prime estimates and partial Euler products (Z:dyadic, Z:analytic)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open PNT

noncomputable section

variable [PeriodRings]
  {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))
  (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace F))

/-- Setting for Z:dyadic and Z:analytic. -/
structure ForPartial : Prop where
  geom : X.Geometric
  semisimple : X.Semisimple
  weights (Y : FRep (QpBar p) (AbsGal F)) (hY : Y.Simple) (h : Y.IsSubquotient X) :
    Y.arithWeight = w
  good : ∀ v ∉ S, X.Good v

open Classical in
def partialTrace (v : FinPlace F) : ℂ :=
  if v ∈ S then 0 else ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v)

/-- Cumulative bound includes the log-weighted trace estimate announced
at Z:joint-measurements. -/
def PartialEstimate : Prop :=
  HasTwistedPrimeLaw (ideals F) (partialTrace X ι w S) (X.tateMult w)

def PartialIntervalEstimate : Prop :=
  ∃ C > 0, ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
    ‖(∑ v ∈ ((ideals F).through (2*x)).filter (fun v => x < (v.q : ℝ)),
       Real.log v.q • (partialTrace X ι w S v *
         Complex.exp (Complex.I * t * Real.log v.q)))
       - X.tateMult w * (∫ y in x..2*x, Complex.exp (Complex.I * t * Real.log y))‖
    ≤ C * twistedError t x

open Classical in
def partialFactor (s : ℂ) (v : FinPlace F) : ℂ :=
  if v ∈ S then 1 else ((X.aFrobRoots v).map (fun a => 1 - ι a * (v.q : ℂ) ^ (-s))).prod⁻¹

structure PartialContinuation (L : MerUnits) : Prop where
  absolutely (s : ℂ) : (w : ℝ) / 2 + 1 < s.re →
    Summable (fun v => ‖partialFactor X ι S s v - 1‖)
  agrees (s : ℂ) : (w : ℝ) / 2 + 1 < s.re → HasProd (partialFactor X ι S s) (L s)
  regular (s : ℂ) : ((w : ℝ) + 1) / 2 < s.re → s ≠ (w : ℂ) / 2 + 1 → L.ord s = 0
  order : L.ord ((w : ℂ) / 2 + 1) = -(X.tateMult w : ℤ)

omit [PeriodRings] in
theorem PartialContinuation.factor_ne_zero {L : MerUnits}
    (h : PartialContinuation X ι w S L)
    {s : ℂ} (hs : (w : ℝ) / 2 + 1 < s.re) (v : FinPlace F) :
    partialFactor X ι S s v ≠ 0 := by
  have hz := h.regular s (by linarith) (by rintro rfl; simp at hs)
  intro e
  exact ((L.ord_eq_zero_iff s).mp hz) ((h.agrees s hs).unique
    (hasProd_zero_of_exists_eq_zero ⟨v, e⟩))

structure PartialPrimeResults : Prop where
  cumulative : PartialEstimate X ι w S
  dyadic : PartialIntervalEstimate X ι w S
  analytic : ∃ L, PartialContinuation X ι w S L

def PartialPrimeTheorem : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace F)),
    ForPartial X w S → PartialPrimeResults X ι w S

end

end OAI.NumberTheory.Langlands.WeightMonodromy
