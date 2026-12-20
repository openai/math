module

public import OAI.NumberTheory.RankCircuits.QPrice.Bounds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-!
# Bridge to OAI.NumberTheory.ExtendedRiemannHypothesis prices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {w : AbsoluteValue K ℝ} {W : Finset S → ℝ}

/-- Conversion to an OAI.NumberTheory.ExtendedRiemannHypothesis price for a target absolute value giving
the scaled charges. -/
def toPrice (p : QPrice S v true k) (hw : IsNonarchimedean w)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c)) :
    Price p.width w where
  val := p.val
  ultra := hw
  val_eq_bot := p.val_eq_bot
  val_tmul := p.val_tmul
  val_smul L c T := by rw [p.val_smul, e]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let := Fintype.ofFinite Y
    refine (p.na_kernel (b := 0) hf ?_ h).trans (zero_add _).le
    intro i
    rw [e, ← logBot_one]
    exact logBot_mono (w.nonneg _) (hi i)
  width_nonneg s _ := p.width_nonneg s
  width_singleton := p.width_singleton_na
  direct := p.direct

/-- Conversely. Requires nonnegative scaling. -/
def ofPrice (q : Price W w) (hk : 0 ≤ k)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c)) :
    QPrice S v true k where
  val := q.val
  val_eq_bot := q.val_eq_bot
  val_tmul := q.val_tmul
  val_smul L c T := by rw [q.val_smul, e]
  mono_kernel hf hi h := by
    refine q.mono_kernel hf ?_ h
    rintro ⟨x,y⟩
    rw [← logBot_le_logBot (w.nonneg _) zero_le_one, ← e]
    simpa using scaleBot_mono hk
      (logBot_mono (v.nonneg _) (ColumnBound.true_iff.mp (hi x) y))
  binary s hs := ⟨_, fun _ hL => q.val_add_le hs hL⟩

lemma ofPrice_width (q : Price W w) (hk : 0 ≤ k)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c))
    {s : Finset S} (hs : s.Nonempty) : (ofPrice q hk e).width s = W s := by
  classical
  have : Nonempty (↥s) := hs.to_subtype
  rw [← mul_left_inj' (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)).ne',
    ← WithBot.coe_eq_coe, ← val_shared]
  simpa [ofPrice, Nat.card_eq_fintype_card] using
    q.val_shared (Subtype.val : s → S) Bool

def toUnitPrice (p : QPrice S v true 1) (hv : IsNonarchimedean v) :
    Price p.width v := toPrice p hv (by simp)

def ofUnitPrice (q : Price W v) : QPrice S v true 1 :=
  ofPrice q zero_le_one (by simp)

lemma exists_target (hv : IsNonarchimedean v) (hk : 0 ≤ k) :
    ∃ w : AbsoluteValue K ℝ, IsNonarchimedean w ∧
      ∀ c, scaleBot k (logBot (v c)) = logBot (w c) := by
  let f x := expBot (scaleBot k (logBot (v x)))
  have m {x y} (h : v x ≤ v y) : f x ≤ f y :=
    expBot_le_expBot.mpr (scaleBot_mono hk (logBot_mono (v.nonneg _) h))
  have hu : IsNonarchimedean f := fun x y =>
    le_max_iff.mpr ((le_max_iff.mp (hv x y)).imp m m)
  have hpos x : 0 ≤ f x := expBot_nonneg _
  let w : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' := by intros; simp only [f, map_mul, logBot_mul, scaleBot_add, expBot_add]
    nonneg' := hpos
    eq_zero' := by intro x; simp [f]
    add_le' := fun x y => (hu x y).trans
      (max_le (le_add_of_nonneg_right (hpos y)) (le_add_of_nonneg_left (hpos x)))
  }
  exact ⟨w, hu, fun _ => (logBot_expBot _).symm⟩

end OAI.NumberTheory.RankCircuits.QPrice
