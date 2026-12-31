module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Costs
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Label
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Test

/-!
# Comparison at a window base point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type} {L : Type} [Lattice L] [Ranked L] [Window L]

/-- Clipped version of box comparison. -/
structure Valid (o : L) (A : Label D I → Clip L) : Prop where
  stationary (p) : (A p).Stationary
  commute (p q) : Commute (A p) (A q)
  mono (p q : Label D I) (hi : p.i = q.i) (hj : p.j = q.j) (hf : p.f ≤ q.f) :
    Below o (A p) (A q)
  zero (p : Label D I) (hf : p.f = 0) : Same o (A p) 1
  rev (p : Label D I) : Same o (A p.rev) (A p)
  add (i j) (f g : D → ℝ) (hf hg hsum) :
    Same o (A ⟨i,j,f+g,hsum⟩) (A ⟨i,j,f,hf⟩ * A ⟨i,j,g,hg⟩)
  triangle (p q r : Label D I) (hi : p.i = r.i) (hj : p.j = q.i) (hk : q.j = r.j)
    (h : ∀ a ∈ tsupport p.f, ∀ b ∈ tsupport q.f,
      p.f a < r.f (a*b) ∧ q.f b < scale a * r.f (a*b)) (n : ℕ) (y x : L)
    (hle : ∀ l : Fin (n+1), x ≤ (A p ^ l.val * A q ^ (n-l.val)).pre o y) :
    x ≤ (A r ^ (n+1)).pre o y


section
omit [MeasurableSpace D] [Setup D]

/-- Height scaling (negative values interpreted as zero). -/
def dose (c : ℝ) (p : Label D I) : Label D I :=
  ⟨p.i,p.j, fun x => max c 0 * p.f x,
    p.test.mul_left continuous_const (fun _ => le_max_right ..)⟩

@[simp] theorem dose_i (c) (p : Label D I) : (dose c p).i = p.i := rfl
@[simp] theorem dose_j (c) (p : Label D I) : (dose c p).j = p.j := rfl

theorem dose_f {c} (h : 0 ≤ c) (p : Label D I) (x) :
    (dose c p).f x = c * p.f x :=
  congrArg (· * p.f x) (max_eq_left h)

theorem dose_tsupport (c) (p : Label D I) :
    tsupport (dose c p).f ⊆ tsupport p.f := tsupport_mul_subset_right

@[simp] theorem dose_one (p : Label D I) : dose 1 p = p :=
  Label.ext rfl rfl (by ext; rw [dose_f zero_le_one,one_mul])

theorem dose_mul {c b} (hc : 0 ≤ c) (hb : 0 ≤ b) (p : Label D I) :
    dose (c*b) p = dose c (dose b p) :=
  Label.ext rfl rfl (by ext; rw [dose_f (mul_nonneg hc hb),dose_f hc,dose_f hb,mul_assoc])

end

namespace Valid

variable {o : L} {A : Label D I → Clip L} (v : Valid o A)

include v


theorem same_mul (p q r : Label D I)
    (pi : p.i = r.i) (pj : p.j = r.j) (qi : q.i = r.i) (qj : q.j = r.j)
    (e : r.f = p.f + q.f) :
    Same o (A r) (A p * A q) := by
  cases p; cases q; cases r
  dsimp at pi pj qi qj e
  subst_vars
  exact v.add _ _ _ _ _ _ _

theorem dose_add (p : Label D I) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Same o (A (dose (a+b) p)) (A (dose a p) * A (dose b p)) := by
  refine v.same_mul _ _ _ rfl rfl rfl rfl ?_
  ext
  rw [Pi.add_apply,dose_f (add_nonneg ha hb),dose_f ha,dose_f hb,add_mul]

theorem dose_nat (p : Label D I) (n : ℕ) : Same o (A (dose n p)) (A p ^ n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,pow_zero]
    exact v.zero _ (by ext; simp [dose])
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    exact (v.dose_add p (Nat.cast_nonneg _) zero_le_one).trans (by
      rw [dose_one]; exact ih.mul_right _)

theorem dosed {c} (hc : 0 < c) : Valid o (fun p => A (dose c p)) where
  stationary _ := v.stationary _
  commute _ _ := v.commute _ _
  mono p q hi hj hf := v.mono _ _ hi hj (fun x => by
    rw [dose_f hc.le,dose_f hc.le]; exact mul_le_mul_of_nonneg_left (hf x) hc.le)
  zero _ hf := v.zero _ (by ext; rw [dose_f hc.le,hf]; simp)

  rev p := by
    have e : dose c p.rev = (dose c p).rev := Label.ext rfl rfl (by
      ext; simp [dose_f hc.le, checkTest, mul_left_comm])
    rw [e]
    exact v.rev _
  add _ _ _ _ _ _ _ := v.same_mul _ _ _ rfl rfl rfl rfl (by ext; simp [dose_f hc.le,mul_add])
  triangle p q r hi hj hk h n y x hle := by
    refine v.triangle (dose c p) (dose c q) (dose c r) hi hj hk ?_ n y x hle
    intro a ha b hb
    simp only [dose_f hc.le]
    rw [mul_left_comm (scale a)]
    obtain ⟨g,k⟩ := h a (dose_tsupport _ _ ha) b (dose_tsupport _ _ hb)
    exact ⟨mul_lt_mul_of_pos_left g hc,mul_lt_mul_of_pos_left k hc⟩

end Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
