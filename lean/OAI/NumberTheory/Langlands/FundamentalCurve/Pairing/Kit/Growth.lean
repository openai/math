module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit
public import OAI.NumberTheory.Langlands.FundamentalCurve.PairingUniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Bounds at matched tuples

Growth on the chart implies that evaluation on matched tuples has growth
controlled by the weight of the pose tuple.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open TimeGroup

variable {k : Type} [Field k] {n : ℕ} (K : Kit k) {b : Bunch K.G.Z n}

namespace Kit

/-- Operator and score rules for a kit. -/
structure Valid : Prop where
  op : K.g.OperatorRules K.s
  play : K.s.Play K.g.model

/-- Matched-tuple growth bound. We don't enforce positivity here. -/
def Bound (b : Bunch K.G.Z n) (a : K.A b) (c : ℝ) : Prop :=
  ∀ p, K.s.height (K.eval b p a) ≤ c * K.weight p

theorem weight_nonneg (p : K.Pose n) : 0 ≤ K.weight p :=
  Finset.sum_nonneg fun _ _ => (scale_pos _).le

variable {K} in
theorem Bound.mono {a c d} (ha : K.Bound b a c) (h : c ≤ d) : K.Bound b a d :=
  fun p => (ha p).trans (mul_le_mul_of_nonneg_right h (K.weight_nonneg _))

theorem weight_diag_le (b : Bunch K.G.Z n) (p : K.Pose n) :
    (∑ i, scale (p (b.idx i))) ≤ b.c.n * K.weight p := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => K.le_weight p (b.idx i)))

theorem le_weight_diag (b : Bunch K.G.Z n) (p : K.Pose n) :
    K.weight p ≤ ∑ i, scale (p (b.idx i)) := by
  let e : Fin n ↪ Fin b.c.n := ⟨b.rep, (show Function.LeftInverse b.idx b.rep from b.idx_rep).injective⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => (scale_pos _).le))
  simp [e, weight]

variable {K} (v : K.Valid)
include v

namespace Valid

theorem growth (b : Bunch K.G.Z n) (a : K.A b) :
    K.s.Growth b.c (fun x => K.g.read x a) := by
  obtain ⟨I,hI⟩ := (show K.g.Chart b.c from a).cover
  exact v.op.growth ((K.g.stage b.c).mem_word I a |>.mp hI).bg

theorem strict (b : Bunch K.G.Z n) (p) (a) : K.s.Strict (K.eval b p a) :=
  v.op.strict a (p ∘ b.idx)

/-- Every chart element has a finite matched-tuple bound. -/
theorem bound (b : Bunch K.G.Z n) (a : K.A b) :
    ∃ C : ℝ, 0 ≤ C ∧ K.Bound b a C := by
  obtain ⟨C,hC,hg⟩ := v.growth b a 1
  refine ⟨C * b.c.n, by positivity, fun p => ?_⟩
  rw [mul_assoc]
  refine (hg (p ∘ b.idx) ?_).trans
    (mul_le_mul_of_nonneg_left (K.weight_diag_le b p) hC)
  intro i j h
  simp [b.part_iff.mp h]

theorem bound_one (b : Bunch K.G.Z n) : K.Bound b 1 0 := by
  let := v.play
  intro p
  simp only [map_one, K.s.height_one, zero_mul, le_refl]

theorem bound_mul {a a' c c'} (ha : K.Bound b a c) (ha' : K.Bound b a' c') :
    K.Bound b (a * a') (c + c') := by
  let := v.play
  intro p
  rw [map_mul, add_mul]
  exact (K.s.mul.height (v.strict b p a).rat (v.strict b p a').rat).trans
    (add_le_add (ha p) (ha' p))

theorem bound_pow {a c} (ha : K.Bound b a c) (j : ℕ) :
    K.Bound b (a ^ j) (j * c) := by
  induction j with
  | zero => simpa using v.bound_one b
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact v.bound_mul ih ha

end Valid
end Kit

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
