module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Optimality

/-! # Visibility and reflection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace Matrix

/-- Switch real and imaginary. -/
def switch : Equiv.Perm Duo := Equiv.swap ((),false) ((),true)

section
variable [StateLaws]
variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma reflect {x : ComplexState A t Unit} (h : x.Maxwell) :
    x.conj = x.reindex switch := by
  let m := (-Complex.I) • (1 : Matrix Unit Unit ℂ)
  have hold : x.act (realify m) = x := by
    change x.label _ = _
    unfold m
    rw [h.scalar (by simp)]
    simp [dial_zero]
  have e : conjMatrix Unit * realify m =
      (1 : Matrix Duo Duo ℝ).submatrix switch.symm id := by
    ext ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
    cases i <;> cases j <;> simp [conjMatrix_def, realify, m, switch] <;> rfl
  have md : (realify m).det ≠ 0 := by
    simp [det_realify, m]
  rw [← act_perm, ← e, act_mul (conjMatrix_det_ne _) md, hold]
  rfl
end

omit [Digit] in
lemma mirror :
    frame plusQ (conjMatrix Unit) = minusQ := by
  apply ContinuousLinearMap.ext
  intro z
  simp [frame, inv_conjMatrix]
  simp [conjMatrix_def, plusQ, minusQ, pairQ, coordQ, Matrix.mulVec_diagonal]

private lemma visibility_boost (a : Bond) :
    ∀ᶠ b in (atTop : Filter Bond),
      ∀ {ι : Type} [Finite ι] {A : Arena} {t : Therm} (x : StateSpace A t ι)
        {k : ℝ} (_ : 1 ≤ k), x.Close a (depth k + (1:ℝ)) → x.Tails a .high 0 →
        x.Close b k ∧ x.Tails b .high 0 := by
  filter_upwards [eventually_ge_atTop ({ a with delay := a.delay * 6 } : Bond)] with b hb
  intro ι _ A t x k hk c d
  constructor
  · intro n hn
    obtain ⟨y,cy,ey⟩ := c n (by
      calc
        _ ≤ (a.delay : ℝ) * (6 * max 1 k) := by
          gcongr
          rw [max_eq_right hk]
          have : (depth k : ℝ) < 4*k+1 := Nat.ceil_lt_add_one (by linarith)
          exact max_le (by linarith) (by linarith)
        _ ≤ n := by
          rw [← mul_assoc]
          apply le_trans _ hn
          gcongr
          have : a.delay * 6 ≤ b.delay := hb.1
          exact_mod_cast this)
    exact ⟨y,cy,ey.trans (hb.2 n)⟩
  · intro B n hn
    have dm : a.delay * 6 ≤ b.delay := hb.1
    obtain ⟨y,ey⟩ := d B n (by omega)
    exact ⟨y,ey.trans (hb.2 n)⟩

lemma radius [StateLaws] (t : Therm) : ∃ b, Radius t b := by
  obtain ⟨a, _, g⟩ := realMaxwell_bounds (ι := Unit) t.width
  obtain ⟨c, _, h⟩ := complexMaxwell_bounds (ι := Unit) t.width
  obtain ⟨b,ab,cb⟩ := ((visibility_boost a).and (visibility_boost c)).exists
  exact ⟨b, {
    real _ _ _ _ hk {_} hx := ab _ hk (g le_rfl hx).close (g le_rfl hx).high
    pair _ _ _ _ hk {_} hx := cb _ hk (h le_rfl hx).close (h le_rfl hx).high
  }⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
