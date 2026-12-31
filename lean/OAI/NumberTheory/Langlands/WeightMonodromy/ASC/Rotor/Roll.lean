module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Draft
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drift
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-! Changing the speed by scaling the marker. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {a : ℝ}

def Motion.fast (m : Motion a) {s : ℝ} (hs : 0 ≤ s) : Motion a where
  age u := m.age (s*u)
  mono _ _ h := m.mono (mul_le_mul_of_nonneg_left h hs)
  range _ := m.range _

theorem Motion.run_scale (m : Motion a) (x : Score2 L) {s : ℝ} (hs : 0 ≤ s) :
    m.run (x.scale s) = (m.fast hs).run x := by
  have h₁ := (x.realizes.scale hs).map m.age m.mono
  have h₂ := x.realizes.map (m.fast hs).age (m.fast hs).mono
  exact Score2.ext (congrArg Score.ge ((h₁.eq_iff h₂).mpr (.of_forall fun _ => rfl)))

theorem Motion.fast_lip (m : Motion a) {s : ℝ} (hs : 0 ≤ s)
    (h : LipschitzWith 1 m.age) (x y : ℝ) :
    |(m.fast hs).age x - (m.fast hs).age y| ≤ s * |x - y| := by
  simpa only [fast, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_nonneg hs]
    using h.dist_le_mul (s*x) (s*y)

variable {b : Plate} (ok : b.OK) {κ : ℝ} (hk : 0 < κ)

def roll (ok : b.OK) (hk : 0 < κ) (z : ℝ) : Motion b.a where
  age := rise b κ z
  mono := rise_mono ok hk z
  range _ :=
    ⟨mul_nonneg ok.age.le (le_min zero_le_one (le_max_left ..)),
      mul_le_of_le_one_right ok.age.le (min_le_left ..)⟩

theorem roll_continuous (z : ℝ) : Continuous (roll ok hk z).age := by
  unfold roll rise; dsimp; fun_prop

private theorem same {m n : Motion a} (e : m.age = n.age) : m = n := by
  cases m; cases n; cases e; rfl

theorem roll_fast {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (roll ok hk (s*z)).fast hs.le = roll ok (div_pos hk hs) z := by
  apply same
  funext u
  change rise b κ _ _ = rise b (κ/s) z u
  rw [rise, rise, div_div_eq_mul_div, ← mul_sub, mul_comm s (u-z)]

theorem roll_scale {s : ℝ} (hs : 0 < s) (z : ℝ) (x : Score2 L) :
    (roll ok hk (s*z)).run (x.scale s) =
      (roll ok (div_pos hk hs) z).run x := by
  rw [Motion.run_scale _ _ hs.le, roll_fast ok hk hs]

theorem draft_roll {G : Type} [Fintype G]
    {K : Type} [CompleteLattice K] [Ranked K] [CutOK K]
    (x : G → Score2 K) (y : Score2 K) (l : ℝ)
    {τ s : ℝ} (ht : 0 ≤ τ) (hs : 0 < s) (z : ℝ) :
    draft l (fun g => (roll ok hk (s*z)).run ((x g).scale s))
        (y.scale (τ*s)) =
      drift x y s τ l _ (rise_mono ok (div_pos hk hs) z) := by
  rw [draft_scale _ _ _ (mul_nonneg ht hs.le)]
  simp_rw [roll_scale ok hk hs z]
  rw [draft, drift, Finset.sum_neg_distrib, mul_assoc (τ*s), ← mul_neg (l / _)]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
