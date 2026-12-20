module

public import OAI.NumberTheory.ShaAV.MX.Draw
public import OAI.NumberTheory.ShaAV.MX.Path.Side
import OAI.NumberTheory.ShaAV.MX.Loc.Rows

/-!
# Common lemmas for path comparisons
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Jets.Raw Filter MvPowerSeries

namespace SAV.MX.Path

variable [NNData] {X : AV} {A : DynData X} {l : ℕ}

local notation "Grid" => A.u.Grid (2^l)
local notation "σ" => Fin X.g

open OAI.NumberTheory.RankCircuits EC

private lemma growth (A : DynData X) (l : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ j k t, t ≤ A.t l j →
      ((t + 2 * (k + A.N l j) : ℕ) : ℝ) ≤ (j + (k : ℝ)) * r := by
  let a := A.rate l / (A.T l : ℝ)
  let b := (X.e : ℝ) * A.rate l
  have hp := A.rate_pos l
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨a + 2*b + 2, by positivity, fun j k t ht => ?_⟩
  have ht' : (t : ℝ) ≤ j * a :=
    (Nat.cast_le.mpr ht).trans (by simpa [a, mul_div_assoc] using (A.t_all l j).2)

  have hN : (A.N l j : ℝ) ≤ j * b := by
    apply (Nat.cast_le.mpr (A.N_le l j)).trans
    unfold b
    rw [Nat.cast_mul, mul_left_comm (j : ℝ)]
    exact mul_le_mul_of_nonneg_left (A.J_le l j) (by positivity)
  push_cast
  nlinarith only [ht', hN, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hb, Nat.cast_nonneg (α := ℝ) j]

lemma price (s : Side A.K Grid σ) :
    ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ j k t, t ≤ A.t l j →
      Cost (s.mat X.wt (A.N l j) k t) ((j + (k : ℝ)) * c) := by
  obtain ⟨r,hr,hg⟩ := growth A l
  obtain ⟨B,hB⟩ := s.bound X.wt X.wt_pos
  refine ⟨r * asum (fun v => Real.log (B v)), fun c hc j k t ht =>
    ⟨fun v => (j + (k : ℝ))*r * Real.log (B v), B.wFinite_log.const_mul _,
      fun v => mul_nonneg (by positivity) (Real.log_nonneg (B.one_le v)), ?_, fun v x y => ?_⟩⟩
  · rw [asum_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · refine (hB _ _ _ _ _ _).trans ?_
    rw [← Real.log_le_iff_le_exp (pow_pos (B.pos v) _), Real.log_pow]
    exact mul_le_mul_of_nonneg_right (hg _ _ _ ht) (Real.log_nonneg (B.one_le v))

lemma margin [AdmKit] (s : ProbeSide A.K Grid σ) :
    ∃ c₀ : ℝ, ∀ c ≥ c₀, ∀ j k, Margin A.K
      (s.side.mat X.wt (A.N l j) k (A.t l j)) ((j + (k : ℝ)) * c) := by
  obtain ⟨c₀,h⟩ := price s.side
  exact ⟨c₀, fun c hc j k => ⟨s.side.mem _ _ _ _, h c hc j k _ le_rfl, s.isUnit .., s.support _ _ _ _⟩⟩

variable [NNTheory] [ArchTorusKit] [PathKit] [X.Algebraic] (W : Draw A l)

variable (A l) in
@[expose] def spot (z : X) (a : A.Path) (g : Grid) :=
  pathPoint X l (X.lift (A.point l g + z) + a.1)

/-- The series being read from a column, at a chosen grid point. -/
@[expose] def signal (j : ℕ) (z : X) (a : A.Path) {k : ℕ} (y : A.Slot l j × Fin k) (g : Grid) :=
  frameEval X A.b l (W.m + W.n j) (spot A l z a g) (W.col j y.1) *
    MvPowerSeries.X (.inl ()) ^ y.2.rev.val

lemma forward (j : ℕ) (z : X) (a : A.Path) (k : ℕ) (x y) :
    (W.pack j).forward z a k x y =
      coeff (key x) (signal W j z a y x.1.1) := by
  rw [Pack.forward, Jets.Jet.press_coeff, signal, key, Loc.coeff_probe_shift]
  rfl

lemma identity [X.Standard] :
    ∀ᶠ j in atTop, ∀ k, (W.pack j).forward 0 A.still k = 1 := by
  filter_upwards [W.identity] with j hj k
  have hv : (W.pack j).eval 0 A.still = 1 := by
    refine Matrix.ext fun i c => ?_
    have he : (W.pack j).eval 0 A.still i c =
        PowerSeries.C ((W.pack j).center 0 i c) :=
      pathEval_zero ..
    rw [he, hj, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  rw [Pack.forward, hv, map_one]

end SAV.MX.Path
