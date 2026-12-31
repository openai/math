module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Local
public import OAI.NumberTheory.Langlands.FRep.Sparse
public import OAI.NumberTheory.Langlands.SampleSet.UpperSample

/-!
# Sparse tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open FRep Polynomial _root_.Filter WeilDegree
local notation "Q" => AlgClosure ℚ

variable {F : Type} [Field F] [NumberField F]

open SampleSet Asymptotics

variable (a b : TraceMember F) (d : ℤ) (E : IntermediateField ℚ Q) (β : ℝ)

/-- Arithmetic size control on a set S containing degree-one places in the
dyadic log windows, except finitely many omissions. -/
structure BandData (S : Set (FinPlace F)) : Prop where
  degree : ∀ v ∈ S, v.q = v.p.val
  covers : ∃ n, ∀ᶠ v in degreeOne F, v ∈ bands F n → v ∈ S
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ β
  bound : ∃ (m : FinPlace F → ℕ) (C : ℝ), 0 ≤ C ∧
    (fun v => Real.log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => Real.log v.q) ∧
    ∀ v ∈ S, 0 < m v ∧ ∃ t ∈ E, (a.X.tate d).aFrobTrace v = a.ι t ∧
      IsIntegral ℤ (m v * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)

def SampleAgreement (S : Set (FinPlace F)) : Prop :=
  ∀ v ∈ S, ∃ t, (a.X.tate d).aFrobTrace v = a.ι t ∧ (b.X.tate d).aFrobTrace v = b.ι t

variable [PeriodRings] [LocalWDData]

structure SampleComparison : Prop where
  result {F : Type} [Field F] [NumberField F] (a b : TraceMember F)
    (d : ℤ) (E : IntermediateField ℚ Q) (β : ℝ) :
    ((a.X.tate d).ArithmeticBound a.ι E β ∨
      (a.X.tate d).SparseArithmeticBound a.ι E β) →
    (a.X.tate d).SparseSameTrace a.ι (b.X.tate d) b.ι → LocalComparison a b

variable {a b d E β} (h : SampleComparison)
include h

theorem SampleComparison.upper (data : (a.X.tate d).ArithmeticBound a.ι E β)
    {U S : Set (FinPlace F)} (hu : ∀ᶠ v in degreeOne F, v ∈ U)
    (hs : ∀ v ∈ S, v.q = v.p.val) (full : UpperFull U S) (agree : SampleAgreement a b d S) :
    LocalComparison a b := by
  obtain ⟨u,hu⟩ := of_upperFull hu hs full
  exact h.result a b d E β (.inl data) ⟨_,_,hu,agree⟩

theorem SampleComparison.band {S : Set (FinPlace F)}
    (data : BandData a d E β S) (agree : SampleAgreement a b d S) :
    LocalComparison a b := by
  obtain ⟨n,hn⟩ := data.covers
  have s := of_band data.degree n hn
  refine h.result a b d E β (.inr ?_) ⟨_,_,s,agree⟩
  obtain ⟨m,C,hC,g,b⟩ := data.bound
  refine ⟨data.finite,data.nonneg,_,_,s,?_,?_,m,g,C,hC,b⟩
  · intro i j h
    exact pow_le_pow_right₀ (by norm_num) h
  · refine isLittleO_iff.mpr fun {ε} he => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (2/ε))] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ',
      pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' he).mp hn) (by positivity)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
