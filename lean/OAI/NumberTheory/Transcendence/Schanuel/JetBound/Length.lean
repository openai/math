module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement

/-!
# From the degree bound to a length bound

A strict embedding identifies the measurement of a profile with that of the pullback.
Applying this identity to the profiles in a certificate gives a strict length bound per
row.
-/

public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Growth Matrix MovingFlags ArithmeticPlane MomentPacking
open scoped Alphabet

variable [StateSpace.Facts]

section

variable {D : Type} {B : ScaledFamily D}
    {k s : LogScale B.U} {N R m : ℕ} {η : ℝ}
    (F : Measurement B k s N R η)

lemma pay_rate (h : 0 ≤ η) (hm : m ≤ N) :
    Rate η N m F.a where
  base := F.a_zero
  mono i j hij hj := by
    rw [← sub_nonneg, ← Finset.sum_Ico_sub F.a hij]
    exact Finset.sum_nonneg fun _ h' =>
      h.trans (F.inc _ ((Finset.mem_Ico.mp h').2.trans_le hj)).1
  pay := by
    calc
      _ = ∑ _ ∈ Finset.range m, η := by simp [mul_comm]
      _ ≤ ∑ l ∈ Finset.range m, (F.a (l + 1) - F.a l) :=
        Finset.sum_le_sum fun l hl => (F.inc _ ((Finset.mem_range.mp hl).trans_le hm)).1
      _ = _ := by rw [Finset.sum_range_sub, F.a_zero, sub_zero]

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

lemma lt_wire {V : Profile B.U L} {T : Profile B.U Unit}
    (hV : V.Tame k s N) (hT : T.Tame k s N)
    (h : V.degreeSum F.a < Fintype.card L * T.degreeSum F.a) :
    (F.x V).length < Fintype.card L * (F.x T).length := by
  rw [F.length hV, F.length hT, ← map_natCast (algebraMap ℝ (RealGerm B.U)) (Fintype.card L), ← map_mul]
  apply algebraMap_strictMono
  rw [Fintype.card_unit, Nat.cast_one, mul_one]
  linarith only [h]

/-- Read a profile certificate in the measurement. -/
lemma Certificate.length_lt
    {X : Profile B.U I}
    {M : D → Matrix I L ℤ} {e : D → Matrix L Unit ℤ}
    (cert : Certificate k s N m η X (matrixGerm B.U M) (matrixGerm B.U e))
    (hη : 0 ≤ η) (hm : m ≤ N)
    (hX : X.Tame k s N) :
    let y := LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (F.x X)
    y.length < Fintype.card L * (LimitState.forward (fun i => ComplexDigits.iAct _ (e i)ᵀ) 1 y).length := by
  intro y
  obtain ⟨C, V, T, hC, hV, hT, widen, inj, low, cost⟩ := cert
  have q : B.QuasiAdditive (fun i => ComplexDigits.iAct (screen k R i) (M i)ᵀ) :=
    .of_additive fun _ => map_add _
  have qc : y ≤ F.x V := by
    rw [← F.forward hV hC inj]
    exact LimitState.forward_mono q (F.le hX hC widen) _
  have qt : F.x T ≤ LimitState.forward (fun i => ComplexDigits.iAct _ (e i)ᵀ) 1 y := by
    have cap := (F.band hT).upper
    rw [← matrixGerm_mul] at low
    apply LimitState.Map.le_forward _ cap
    refine (LimitState.map_from_forward q).mpr ⟨?_,
      LimitState.map_of_bounds (.of_additive fun _ => map_add _) le_rfl cap⟩
    apply (F.arrow hT hX low).congr
    intro i v
    rw [transpose_mul, ComplexDigits.iAct_mul]
  exact (LimitState.length_mono qc).trans_lt
    ((lt_wire F hV hT (cost F.a (pay_rate F hη hm))).trans_le
      (mul_le_mul_of_nonneg_left (LimitState.length_mono qt) (Nat.cast_nonneg _)))

end

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
  {U : Ultrafilter ℕ}

/-- Multiplicity choices furnishing the gap for all measurements at η. -/
structure Gap (P : ApproxData J y z U) (η : ℝ) (d m : ℕ) : Prop where
  pos : 0 < d
  le : d ≤ m
  length_lt {D : Type} {B : ScaledFamily D} (t : Focus P B.U) {k s : LogScale B.U} {N R b : ℕ}
    (F : Measurement B k s N R η)
    (hfit : t.Fits k s) (hm : m ≤ N) (hd : b + d ≤ N)
    {X : Profile B.U (Mon (Option ι) d)} (hx : X.Tame k s N)
    (hp : JetProfile y z m b X) :
    let Y := LimitState.forward
      (fun i => ComplexDigits.iAct _ (momentMap d (P.p (t.a i) : ℤ) (P.W (t.a i)))ᵀ) 1 (F.x X)
    Y.length < Fintype.card (Mon J d) *
      (LimitState.forward (fun _ => ComplexDigits.iAct _ (evalColumn d 0)ᵀ) 1 Y).length

lemma Certificates.gap (h : Certificates) (P : ApproxData J y z U) {η : ℝ} (pos : 0 < η) :
    ∃ d m, Gap P η d m := by
  obtain ⟨d, m, hd, hm, get⟩ := h _ _ P η pos
  refine ⟨d, m, hd, hm, ?_⟩
  intro D B t k s N R b F hfit mn bd X hx hp
  apply Certificate.length_lt F _ pos.le mn hx
  rw [← momentMap_germ, matrixGerm_const, map_evalColumn]
  exact get t k s N b X hfit mn bd hp

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
