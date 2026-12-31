module

public import OAI.NumberTheory.Langlands.HighDigitsCount
public import OAI.NumberTheory.Langlands.WeightMonodromy.HighBound
public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Descent
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.RootsClass
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.FRep.TraceBasic

/-!
# High digits of Frobenius powers

Deduction from Weight Monodromy, Exact Comparison etc. of `prop:powers`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands

open _root_.Polynomial _root_.NumberField WeilDegree

/-- For any finite list of the indicated kind (repetitions arbitrary; the
manuscript repeats each representation its dimension many times for D[0]),
the minimal polynomial of positive arithmetic Frobenius on the sum of the
monodromy coinvariants has a model over the coefficient integers; on mapping
the model into a completion, the power remainders satisfy polynomial high-digit
count and thus the required subexponential limits.

For the `P` use the conclusion with a codec having the
compatible embedding of E -- then after extending scalars this polynomial
is literally the minimal polynomial. -/
def Powers [PeriodRings] [LocalWDData] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (V : I → FRep (QpBar p) (AbsGal F))
    (E : IntermediateField ℚ (AlgClosure ℚ)) [NumberField E]
    (ι : AlgClosure ℚ →+* QpBar p) (α : ℝ), 0 ≤ α →
    (∀ i, (V i).Geometric) → (∀ i, (V i).Simple) → (∀ i, (V i).Effective) →
    (∀ i, (V i).IntegralBound ι E α) →
    ∀ (v : FinPlace F) (g : LocalWeil v.Comp), 0 < deg g →
    ∃ P : Polynomial (𝓞 E), P.Monic ∧
      P.map (ι.comp ((algebraMap E (AlgClosure ℚ)).comp (algebraMap (𝓞 E) E))) =
        minpoly (QpBar p) ((FRep.pi fun i => ((V i).wd v).coinv).ρ g) ∧
      ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
        (c : Codec E K), Counts c (P.map c.int) ((v.q : ℝ) ^ ((deg g : ℝ) * α)) ∧
        ∀ j : K →+* QpBar p, j.comp c.emb = ι.comp (algebraMap E (AlgClosure ℚ)) →
          (P.map c.int).map (j.comp (integers K).subtype) =
            minpoly (QpBar p) ((FRep.pi fun i => ((V i).wd v).coinv).ρ g)

theorem provePowers [PeriodRings] [LocalWDData] [RecognitionTheorem] [GoodPrimeTheorem]
    [GlobalWeightMonodromy] [ExactComparison] : Powers := by
  intro F _ _ p _ I _ V E _ ι α hα geo simple eff bd v g pos
  let X := FRep.pi fun i => ((V i).wd v).coinv
  let P := minpoly (QpBar p) (X.ρ g)
  let R := (v.q : ℝ) ^ ((deg g : ℝ) * α)
  have m : P.Monic := minpoly.monic (IsIntegral.of_finite ..)
  have ho : RootsOver ι E P.roots := by
    intro j hj
    have h (i) : SameWD ι j ((V i).wd v) ((V i).wd v) :=
      ExactComparison.compare (geo i) (simple i).semisimple (geo i) (simple i).semisimple
        ((bd i).traceField.sameTrace_of_agree hj) v
    choose Y hι hj using h
    let Z := FRep.pi fun i => (Y i).coinv
    let p₀ := minpoly (AlgClosure ℚ) (Z.ρ g)
    have e (σ) (hs : ∀ i, ((Y i).map σ).Iso ((V i).wd v)) : P = p₀.map σ :=
      minpoly_map σ ((FRep.map_pi_iso σ _).trans (FRep.Iso.pi fun i =>
        ((Y i).map_coinv σ).trans (hs i).coinv)) g
    nth_rw 1 [e ι hι]
    rw [e j hj]
    exact .of_map _
  have hall (x) (hx : x ∈ P.roots) : IsIntegral ℤ x ∧ AllNormLe x R := by
    let := Fintype.ofFinite I
    have h : x ∈ X.roots g :=
      Multiset.mem_of_le (roots.le_of_dvd (LinearMap.charpoly_monic _).ne_zero
        (LinearMap.minpoly_dvd_charpoly _)) hx
    unfold X at h
    rw [FRep.roots_pi, Multiset.mem_sum] at h
    obtain ⟨i, _, hi⟩ := h
    exact highBound (geo i) (simple i) (eff i) (bd i) v g pos x hi
  obtain ⟨p', m', e, d⟩ := descend m ho hall
  refine ⟨p', m', e, ?_⟩
  intro K _ _ _ c
  refine ⟨counts_of_disk c (Real.one_le_rpow (by exact_mod_cast v.one_lt_q.le)
    (by positivity)) m' d, ?_⟩
  intro j hj
  rw [map_map]
  refine Eq.trans ?_ e
  exact (congrArg (fun t => p'.map t) (RingHom.ext fun x =>
    RingHom.congr_fun hj x))

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
