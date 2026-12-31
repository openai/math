module

public import OAI.NumberTheory.Langlands.ArithGeneric

/-!
# Generic amplitudes, levels and indicator points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Row

open ArithmeticIntersections Arith

variable {R : Arith} [LengthComplete R.G]
    {A B : Row R.B}

/-- Level. -/
def test (A : Row R.B) (x : R.generic A) (s : ℝ) := (A.toScore x).toScore.ge s

/-- Indicator point. -/
def indicator (A : Row R.B) (u : A.bdl.Cut) := A.ofScore (.ind u)

lemma test_act (e : A.Iso B) (x : R.generic A) (s) :
    B.test (R.generic.act e x) s = e.bdlGen.sub (A.test x s) := rfl

lemma test_indicator (u) (s) :
    A.test (A.indicator u) s = if s ≤ 0 then ⊤ else if s ≤ 1 then u else ⊥ := rfl

lemma test_indicator_one (A : Row R.B) (u) : A.test (A.indicator u) 1 = u := by
  rw [test_indicator,ite_eq_right zero_lt_one.not_ge,ite_eq_left le_rfl]

lemma ext_test {x y : R.generic A} (h : ∀ s, A.test x s = A.test y s) : x = y :=
  A.toScore.injective (Score2.toScore_injective (Score.ext (funext h)))

abbrev axes (A B : Row R.B) : IndepPair A.bdl.Cut B.bdl.Cut (A * B).bdl.Cut :=
  Sb.pair _ _

lemma test_left (B : Row R.B) (x : R.generic A) (s) :
    (A * B).test (R.generic.mul x 0) s = (A.axes B).left (A.test x s) := by
  rw [test,toScore_mul,toScore_zero,Score2.toScore_tensor]
  exact congr_arg (·.ge s) ((A.axes B).tensor_zero _)

lemma test_right (A : Row R.B) (y : R.generic B) (s) :
    (A * B).test (R.generic.mul 0 y) s = (A.axes B).right (B.test y s) := by
  rw [test,toScore_mul,toScore_zero,Score2.toScore_tensor]
  exact congr_arg (·.ge s) ((A.axes B).zero_tensor _)

lemma indicator_act (e : A.Iso B) (u) :
    B.indicator (e.bdlGen.sub u) = R.generic.act e (A.indicator u) := by
  refine ext_test fun s => ?_
  rw [test_indicator,test_act,test_indicator]
  split_ifs <;> simp

lemma indicator_left (A B : Row R.B) (u) :
    (A * B).indicator ((A.axes B).left u) = R.generic.mul (A.indicator u) 0 := by
  refine ext_test fun s => ?_
  rw [test_indicator,test_left,test_indicator]
  split_ifs <;> simp

lemma indicator_right (A B : Row R.B) (u) :
    (A * B).indicator ((A.axes B).right u) = R.generic.mul 0 (B.indicator u) := by
  refine ext_test fun s => ?_
  rw [test_indicator,test_right,test_indicator]
  split_ifs <;> simp

/-- Transport a cut cylinder by an isomorphism changing bracketing
and processing two registers. -/
lemma rebraid_rect {C D : Row R.B} (e : (A*B*C).Iso (A*D))
    (f : R.generic B → R.generic D)
    (hf : f 0 = 0)
    (he : ∀ x y, R.generic.act e (R.generic.mul (R.generic.mul x y) 0)
        = R.generic.mul x (f y)) (u : A.bdl.Cut) (y : R.generic B) (t) :
    e.bdlGen.sub (((A*B).axes C).left ((A.axes B).rect u (B.test y t))) =
      (A.axes D).rect u (D.test (f y) t) := by
  rw [IndepPair.rect,IndepPair.rect,map_inf,map_inf,
    ← A.test_indicator_one u,
    ← test_left,← test_right,← test_left,← test_left,
    ← test_act,← test_act,he,he,hf,test_left,test_right]

lemma rebraid_iSup {C D : Row R.B} (e : (A*B*C).Iso (A*D))
    (f : R.generic B → R.generic D)
    (hf : f 0 = 0)
    (he : ∀ x y, R.generic.act e (R.generic.mul (R.generic.mul x y) 0)
        = R.generic.mul x (f y))
    {ι : Type*} (u : ι → A.bdl.Cut) (y : R.generic B) (t : ι → ℝ) :
    ∃ w, (⨆ i, (A.axes D).rect (u i) (D.test (f y) (t i))) =
      e.bdlGen.sub (((A*B).axes C).left w) := by
  refine ⟨⨆ i, (A.axes B).rect (u i) (B.test y (t i)), ?_⟩
  let P := (A*B).axes C
  have h (z : ι → _) : P.left (⨆ i, z i) = ⨆ i, P.left (z i) := P.leftHom.map_iSup z
  rw [h,map_iSup]
  exact iSup_congr fun i => (rebraid_rect e f hf he ..).symm

end OAI.NumberTheory.Langlands.Row
