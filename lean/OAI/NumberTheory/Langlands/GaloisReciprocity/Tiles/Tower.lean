module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Exponential scales and between constructions

Conveniences for choosing clocks. Power gaps on the exponential
scale correspond to ordinary Archimedean gaps on the log scale.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope]
variable {x y z : HR}

lemma ex_pos (x : HR) : 0 < x.exp := by pulse; exact Real.exp_pos _
lemma ex_le : x.exp ≤ y.exp ↔ x ≤ y := by pulse; exact Real.exp_le_exp
lemma ex_lt : x.exp < y.exp ↔ x < y := not_iff_not.mp (by simp [ex_le])
lemma ex_add (x y : HR) : (x+y).exp = x.exp*y.exp := by pulse; exact Real.exp_add ..
lemma ex_neg (x : HR) : (-x).exp = x.exp⁻¹ := by pulse; exact Real.exp_neg _
lemma ex_mul_nat (n : ℕ) (x : HR) : (n * x).exp = x.exp ^ n := by
  pulse; exact Real.exp_nat_mul ..
lemma ex_log (hx : 0 < x) : x.log.exp = x := by pulse [hx]; exact Real.exp_log
lemma log_ex (x : HR) : x.exp.log = x := by pulse; exact Real.log_exp _

lemma le_ex (x : HR) : x ≤ x.exp := by
  pulse; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma huge_ex (hx : Huge x) : Huge x.exp := hx.mono (le_ex _)
lemma huge_log (hx : Huge x) : Huge x.log := by
  refine huge_iff.mpr fun n => ?_
  rw [← ex_lt, ex_log hx.pos]
  have : (n : HR).exp = uf.std (Real.exp n) := by pulse; rfl
  rw [this]; exact (limited_std _).lt hx

lemma moderate_ex (hx : Huge x) (h : y ≼ₙ x) : Moderate x.exp y.exp := by
  obtain ⟨n,hn⟩ := leO_iff.mp h
  rw [abs_of_pos hx.pos] at hn
  refine (huge_ex hx).moderate_iff.mpr ⟨n,?_⟩
  rw [abs_of_pos (ex_pos y), ← ex_mul_nat, ex_le]
  exact (le_abs_self y).trans hn

lemma moderate_of_log (hx : Huge x) (p : 0 < y) (h : y.log ≼ₙ x) : Moderate x.exp y := by
  simpa only [ex_log p] using moderate_ex hx h

lemma moderate_inv_of_log (hx : Huge x) (p : 0 < y) (h : y.log ≼ₙ x) : Moderate x.exp y⁻¹ := by
  simpa only [ex_neg,ex_log p] using moderate_ex hx (neg_leO.mpr h)

lemma log_of_moderate (hx : Huge x) (p : 1 ≤ y) (h : Moderate x.exp y) : y.log ≼ₙ x := by
  obtain ⟨n,hn⟩ := (huge_ex hx).moderate_iff.mp h
  have a : 0 ≤ y.log := by pulse [p]; exact Real.log_nonneg
  refine leO_iff.mpr ⟨n,?_⟩
  rw [abs_of_nonneg a, abs_of_pos hx.pos, ← ex_le,
    ex_log (one_pos.trans_le p), ex_mul_nat]
  exact (le_abs_self y).trans hn

lemma powerGap_ex (hx : Huge x) (p : 0 < y) (h : x ≺ₙ y) : PowerGap x.exp y.exp := by
  refine not_moderate.mp fun m => not_leO.mpr h ?_
  have : 1 ≤ y.exp := by pulse [p] with p; exact Real.one_le_exp p.le
  simpa only [log_ex] using log_of_moderate hx this m

lemma negligible_ex_neg (hx : Huge x) (p : 0 < y) (h : x ≺ₙ y) :
    Negligible x.exp (-y).exp := by
  rw [ex_neg,negligible_inv (ex_pos y).ne']
  exact (powerGap_ex hx p h).not_moderate

lemma ltO_log (hx : Huge x) (hy : Huge y) (h : PowerGap x y) : x.log ≺ₙ y.log := by
  refine not_leO.mp fun a => h.not_moderate ?_
  simpa only [ex_log hx.pos,ex_log hy.pos] using moderate_ex (huge_log hx) a

lemma log_ltO (hx : Huge x) : x.log ≺ₙ x := by
  have p := (huge_log hx).pos
  have k : x.log ^ 2 ≤ 4 * x := by
    have e : x.log ≤ 2 * (x.log / 2).exp := by linarith [le_ex (x.log / 2)]
    refine (pow_le_pow_left₀ p.le e 2).trans_eq ?_
    rw [mul_pow,sq ((x.log / 2).exp),← ex_add,add_halves,ex_log hx.pos]; ring
  rw [← mul_ltO_mul_right p.ne', ← sq]
  refine (leO_of_le (sq_nonneg _) k).trans_lt ?_
  rw [mul_comm x _, mul_ltO_mul_right hx.pos.ne']
  exact LeO.trans_lt (limited_ofNat _) (huge_log hx).2

lemma gap_ex (hx : Huge x) : PowerGap x x.exp := by
  simpa only [ex_log hx.pos] using powerGap_ex (huge_log hx) hx.pos (log_ltO hx)

lemma gap_log (hx : Huge x) : PowerGap x.log x := by
  simpa only [ex_log hx.pos] using gap_ex (huge_log hx)

lemma between_ltO (hx : Huge x) (hy : Huge y) (h : x ≺ₙ y) :
    ∃ z, Huge z ∧ x ≺ₙ z ∧ z ≺ₙ y := by
  let z := (x*y).sqrt
  have p := mul_pos hx.pos hy.pos
  have hz : 0 < z := by dsimp only [z]; pulse [p]; exact Real.sqrt_pos.mpr
  have e : z ^ 2 = x*y := by dsimp only [z]; pulse [p] with t; exact Real.sq_sqrt t.le
  have q : x ≺ₙ z := by
    refine not_leO.mp fun n => not_leO.mpr h ?_
    have m := n.pow 2
    rw [e,mul_comm x y,sq,mul_leO_mul_right hx.pos.ne'] at m
    exact m
  refine ⟨z,hx.mono (q.lt hz.le).le,q,?_⟩
  rw [← mul_ltO_mul_right hz.ne', ← sq,e,mul_comm y z,mul_ltO_mul_right hy.pos.ne']
  exact q

lemma between_gap (hx : Huge x) (hy : Huge y) (h : PowerGap x y) :
    ∃ z, Huge z ∧ PowerGap x z ∧ PowerGap z y := by
  obtain ⟨z,hz,h₁,h₂⟩ := between_ltO (huge_log hx) (huge_log hy) (ltO_log hx hy h)
  exact ⟨z.exp,huge_ex hz,
    ex_log hx.pos ▸ powerGap_ex (huge_log hx) hz.pos h₁,
    ex_log hy.pos ▸ powerGap_ex hz (huge_log hy).pos h₂⟩

/-- A clock starting at one scale, well below another. -/
lemma start_clock (hx : Huge x) (hy : Huge y) (h : PowerGap x y) :
    ∃ _ : Clock, base = x ∧ PowerGap fuel y := by
  obtain ⟨r,hr,xr,ry⟩ := between_gap hx hy h
  obtain ⟨f,hf,rf,fy⟩ := between_gap hr hy ry
  exact ⟨⟨x,r,f,hx,hr,xr,hf,rf⟩,rfl,fy⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
