module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Data

/-!
# Parallelogram reduction by doubling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open scoped NNReal
open Filter

variable {L V : Type} [CompleteLattice L] [Ranked L]
variable [AddCommGroup V] {M : MirrorData L V}

theorem Basic.quad_of_one_side (hb : M.Basic)
    (half : ∀ (x y : V) (u : L), M.d (y+x) u ≠ ⊥ → M.d (y-x) u ≠ ⊥ →
      (((M.val (y+x) u + M.val (y-x) u)/2 : ℝ) : EReal) ≤ M.d x u + M.d y u) :
    M.QuadLaw := by
  intro x y u
  apply le_antisymm
  · by_cases h : M.d (x+y) u + M.d (x-y) u = ⊥
    · rw [h]; exact bot_le
    obtain ⟨hp,hm⟩ := EReal.add_ne_bot_iff.mp h
    rw [add_comm (M.d x u) (M.d y u)]
    refine le_trans ?_ (add_le_add (half y x u hp hm) (half y x u hp hm))
    rw [← M.val_eq hp, ← M.val_eq hm, ← EReal.coe_add, ← EReal.coe_add,
      add_halves]
  · by_cases h : M.d x u + M.d y u = ⊥
    · rw [h]; simp
    obtain ⟨hx,hy⟩ := EReal.add_ne_bot_iff.mp h
    have double (z : V) (hz : M.d z u ≠ ⊥) :
        M.d ((2 : ℕ) • z) u = ↑(4 * M.val z u) := by
      rw [hb.scale _ _ (by decide), Degree.smul_apply, ← M.val_eq hz, ← EReal.coe_mul]
      norm_num
    have spec := half (x-y) (x+y) u
    unfold val at spec
    rw [show x+y+(x-y) = (2 : ℕ) • x by abel,
      show x+y-(x-y) = (2 : ℕ) • y by abel,
      double _ hx, double _ hy, EReal.toReal_coe, EReal.toReal_coe] at spec
    rw [add_comm (M.d (x+y) u)]
    refine le_trans ?_ (spec (EReal.coe_ne_bot _) (EReal.coe_ne_bot _))
    rw [← M.val_eq hx, ← M.val_eq hy, ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (le_of_eq (by ring))

def twinSlope : Bool → ℤ
| false => 1
| true => -1

theorem twin_finite (x y : V) (u : L)
    (hp : M.d (y+x) u ≠ ⊥) (hm : M.d (y-x) u ≠ ⊥) (i : Bool) :
    M.d (y + twinSlope i • x) u ≠ ⊥ := by
  cases i
  · simpa [twinSlope]
  · simpa [twinSlope, sub_eq_add_neg] using hm

theorem graphEuler_twin (M : MirrorData L V) (x y : V) (u : L) (R : ℝ≥0) :
    M.graphEuler x y (fun _ => R/2) twinSlope (fun _ => u) =
      M.e x y + R*((M.val (y+x) u + M.val (y-x) u)/2) + (R : ℝ)^2*rk u := by
  simp [graphEuler, twinSlope, sub_eq_add_neg]
  ring

theorem rear_twin (R : ℝ≥0) :
    rear (fun _ => R/2) twinSlope = (fun _ => R/2) := by
  funext i
  cases i <;> simp [twinSlope, rear]

omit [AddCommGroup V] in
theorem tilted_twin [CutOK L] (M : MirrorData L V) (x : V) (u : L) (R : ℝ≥0) :
    M.tilted x (fun _ : Bool => R/2) (fun _ => u) =
      M.d x + R • Degree.cut u := by
  rw [tilted, Fintype.sum_bool, ← add_smul, add_halves]

/-- Extraction principle: optimization with an increasingly strong
quadratic penalty recovers an upper-semicontinuous value. -/
theorem extract {X : Type*} [PseudoMetricSpace X] [Zero X]
    {f : X → EReal} {p : X} {a C : ℝ} (e : ℝ)
    (usc : UpperSemicontinuousAt f p)
    (hC : 0 ≤ C)
    (growth : ∀ q, f q ≤ ↑(C * dist q 0))
    (win : ∀ R : ℝ, 0 < R → ∃ q, ↑(a + e/R + R * dist q p ^ 2) ≤ f q) :
    ↑a ≤ f p := by
  by_contra! bad
  obtain ⟨b,fb,ba⟩ := EReal.exists_between_coe_real bad
  rw [EReal.coe_lt_coe_iff] at ba
  obtain ⟨δ,hd,small⟩ := Metric.eventually_nhds_iff.mp (usc _ fb)
  obtain ⟨R,hR⟩ := exists_gt (max (max 1 (-e/(a-b)))
    (1 + (C^2+C*dist p 0-b)/δ^2))
  obtain ⟨⟨h1,hr⟩,hs⟩ := (max_lt_iff.trans (and_congr_left' max_lt_iff)).mp hR
  have pos : 0 < R := by linarith
  have lb : b < a + e/R := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ pos]
    rw [div_lt_iff₀ (sub_pos.mpr ba)] at hr
    linarith
  obtain ⟨q,hq⟩ := win R pos
  rcases lt_or_ge (dist q p) δ with h|h
  · exact not_lt_of_ge (le_trans lb.le (le_add_of_nonneg_right
      (mul_nonneg pos.le (sq_nonneg (dist q p)))))
      (EReal.coe_lt_coe_iff.mp (hq.trans_lt (small h)))
  · have low : C^2+C*dist p 0-b < (R-1)*dist q p^2 :=
      ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp (by linarith only [hs])).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) (sub_nonneg.mpr h1.le))
    have hi := (EReal.coe_le_coe_iff.mp (hq.trans (growth q))).trans
      (mul_le_mul_of_nonneg_left (dist_triangle q p 0) hC)
    linarith only [lb,low,hi,sq_nonneg (dist q p - C),sq_nonneg C,sq_nonneg (dist q p)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
