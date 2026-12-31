module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WaveTransfer
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Ledger
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
import OAI.NumberTheory.Langlands.Tits.Heating
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Offset entropy

Target fidelity estimate: in fine thermal coordinates, cut an offset
below a fixed large depth. Its entropy at duration T is at least −ε w T.
Via ψ Lipschitzness and thermal calibration we can compare with the coarse
grid directly, despite diverging depth on the fine side. This substitutes
for an offset telescoping in the manuscript.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

namespace Offset

variable {A U : Lab finiteKit} {H : Geo finiteKit}
  {w T I e : ℝ} {x y : State H A}

/-- Shifted squared norm with a lon cross term. -/
def drift (T : ℝ) (x : State H A) : ℝ :=
  dist x 0 ^ 2 - 2 * T * lon x

private lemma stability (p : Piece A U)
    (ht : 0 ≤ T) (hw : 0 ≤ w)
    (he : 0 ≤ e) (zero : entropy p.compl x = 0)
    (bound : drift T x + rate H U * T ^ 2 ≤ I * (T ^ 2 * w))
    (err : drift T x - drift T y ≤ e * (T ^ 2 * w))
    (d : dist y x ≤ e * (T * √w)) :
    -(e * (1 + 2 * √I + e) / 2) * T * w ≤ entropy p.compl y := by
  rcases ht.eq_or_lt with h|h
  · subst T
    simp only [zero_mul, mul_zero, dist_le_zero] at d
    rw [d, zero]
    simp
  let ξ := dilate T (coolDir H p)
  have eq z : ξ.psi 0 z ^ 2 = drift T z + rate H U * T ^ 2 - 2 * T * entropy p.compl z := by
    unfold drift ξ
    rw [Tits.psi_sq, Tits.dilate_busemann _ _ _ ht, dist_dilate_zero _ ht, mul_pow,
      coolDir_speed_sq, busemann_coolDir]
    ring
  have bx : ξ.psi 0 x ≤ √I * (T * √w) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [eq, zero, mul_zero, sub_zero]
    refine bound.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hw]
    exact mul_le_mul_of_nonneg_right
      (by rcases le_total 0 I with a|a; rw [Real.sq_sqrt a]; exact a.trans (sq_nonneg _)) (by positivity)
  rw [dist_comm] at d
  have byy := pow_le_pow_left₀ (ξ.psi_nonneg ..)
    ((ξ.psi_le_add 0 x y).trans (add_le_add le_rfl d)) 2
  rw [add_sq, eq, eq, zero] at byy
  apply le_of_mul_le_mul_left _ (show 0 < 2 * T by positivity)
  linear_combination byy + err + 2 * (e * T * √w) * bx + ((e * T) ^ 2 + 2 * √I * e * T ^ 2) * Real.sq_sqrt hw

variable {ι : Type} [Fintype ι] {b f : Box ι} {ε : ℝ} {M : Lab finiteKit}

private lemma drift_cal [ThermalAPI] (g : Good H w)
    (hp : 0 ≤ ε) (hle : ε ≤ 1) (hb : b.Good ε) (ht : 0 ≤ T) (M : Lab finiteKit) :
    |drift T (b.state H (none : Option (Smooth ι M)) T) -
      (Nat.card ι * (c2 H w none - 2 * cLen H w) - b.logBins) * (T ^ 2 * w)| ≤
      3 * (thermalC * dimCost ι * ε ^ (1 / 16 : ℝ)) * (T ^ 2 * w) := by
  let m : Msg ι ℝ M := ⟨fun _ => 1, none, fun _ => 0⟩
  have h := g.thermal.calibrated _ m ⟨fun _ => zero_lt_one, by intro s hs; cases hs⟩
    (by intro s hs; cases hs) hp hle hb ht
  have k := g.thermal.length _ m.smooth hp hle hb ht
  have : correction H w m = Fintype.card ι * c2 H w none := by simp [correction, m, Msg.scale]
  rw [this] at h
  rw [Nat.card_eq_fintype_card]
  unfold drift
  rw [abs_le] at h k ⊢
  constructor
  · linear_combination h.1 + 2 * T * k.2
  · linear_combination h.2 + 2 * T * k.1

open Lab

abbrev keeps (c : Levels b f) := c.tile.prod b.noise.lab

/-- Detector head, before appending outer code. -/
def head (c : Levels b f) (M : Lab finiteKit) :
    Piece (f.noise.lab.prod M) (keeps c) :=
  ⟨M.prod c.offset, (c.openGate M).trans ((Gate.refl _).prod (.assoc ..) |>.trans (Gate.assoc ..).symm)⟩

lemma residual (c : Levels b f) (v : f.noise.lab.prod M) :
    (head c M).compl v = ((v.2, (c.e v.1).2.2) : M.prod c.offset) := rfl

private lemma blank (c : Levels b f) (T : ℝ) :
    entropy (head c M).compl ((c.pad H T M).app (b.state H none T)) = 0 := by
  let q := ((Piece.snd b.noise.lab M).prod (.all c.offset)).comp (.snd c.tile _)
  have eq v : (head c M).compl ((c.openGate M).symm v) = q v := by
    let read (v : c.room M) := (v.2.1.2, v.2.2)
    change read (c.openGate M ((c.openGate M).symm v)) = read v
    rw [Gate.apply_symm_apply]
  rw [Levels.pad_app, entropy_push_of _ q _ (fun v w => by rw [eq, eq]; rfl)]
  unfold q
  rw [entropy_comp_snd, entropy_prod, ← Box.W_zero, Box.W_none, entropy_snd, lon_zero,
    entropy_zero]
  ring

variable {n : ℕ+} {d : ℕ}

lemma keeps_log (c : b.Cut f) (hn : ∀ i, (b i).depth = n) :
    Real.log (Nat.card (keeps c.levels)) = f.logBins + Nat.card ι * Real.log n.val := by
  change Real.log (Nat.card (c.levels.tile × b.Noise) : ℝ) = _
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, Box.card_noise, Nat.cast_mul,
    Real.log_mul, ← Box.log_card_bin f, c.log, Box.card_depth]
  simp only [hn, Nat.cast_pow, Finset.prod_const, Finset.card_univ, Real.log_pow,
    Nat.card_eq_fintype_card]
  ring
  all_goals exact_mod_cast (Nat.card_pos).ne'

private lemma change (c : b.Cut f) (g : Good H w) (x : State H (b.noise.lab.prod M)) :
    drift T ((c.levels.pad H T M).app x) =
      drift T x - (f.logBins - b.logBins) * (T ^ 2 * w) := by
  unfold drift
  rw [Levels.pad_app, lon_push, lon_tens, lon_tens, lon_zero, lon_anchor, dist_push_zero,
    dist_tens_zero_sq, dist_tens_zero_sq, dist_self, dist_anchor_zero_sq, g.rate,
    ← Box.log_card_bin, ← Box.log_card_bin, c.log]
  ring

def tol (d : ℕ) (r : ℝ) :=
  (640 + 6 * thermalC) * (d + 1) * r⁻¹ ^ (1 / 16 : ℝ)

def deposit (d : ℕ) (r : ℝ) :=
  d * (Real.log r + 2 * thermalC) + tol d r

def error (d : ℕ) (r : ℝ) :=
  tol d r * (2 + deposit d r + tol d r) / 2

variable [ThermalAPI]

lemma tol_nonneg {r : ℝ} (h : 0 < r) : 0 ≤ tol d r := by
  have := one_le_thermalC
  unfold tol
  positivity

lemma deposit_nonneg {r : ℝ} (h : 1 ≤ r) : 0 ≤ deposit d r := by
  have := one_le_thermalC
  unfold deposit
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg h) (by positivity)))
    (tol_nonneg (by positivity))

lemma lower [ReadingComparisonResults] (c : b.Cut f)
    (dep : ∀ i, (b i).depth = n)
    (hb : b.Good (n.val : ℝ)⁻¹) (hf : f.Good (n.val : ℝ)⁻¹)
    (dim : Nat.card ι ≤ d)
    (g : Good H w) (ht : 0 ≤ T) (M : Lab finiteKit) :
    -error d n.val * T * w ≤
      entropy (head c.levels M).compl (f.state H none T) := by
  have hn : 1 ≤ (n.val : ℝ) := by exact_mod_cast n.pos
  have hp : 0 ≤ (n.val : ℝ)⁻¹ := by positivity
  have hle := inv_le_one_of_one_le₀ hn
  have hw := g.pos.le
  have := one_le_thermalC
  have dim' : (Nat.card ι : ℝ) ≤ d := by exact_mod_cast dim
  have dc : dimCost ι ≤ d + 1 := add_le_add dim' le_rfl
  have dc0 : 0 ≤ dimCost ι := by unfold dimCost; positivity
  let E := tol d n.val
  have he : 0 ≤ E := tol_nonneg (by positivity)
  have heat : 2 * (3 * (thermalC * dimCost ι * (n.val : ℝ)⁻¹ ^ (1 / 16 : ℝ))) ≤ E := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    unfold E tol
    gcongr
    linarith
  have I := deposit_nonneg (d := d) hn
  have x := (abs_le.mp (drift_cal g hp hle hb ht M)).2
  have y := (abs_le.mp (drift_cal g hp hle hf ht M)).1
  refine le_trans ?_ (stability (I := deposit d n.val) _ ht hw he (blank _ T) ?_ ?_ ?_)
  · unfold error
    have : 1 + 2 * √(deposit d n.val) ≤ 2 + deposit d n.val := by
      nlinarith [Real.sq_sqrt I, sq_nonneg (√(deposit d n.val) - 1)]
    change -(E * _ / 2) * T * w ≤ _
    gcongr
  · have fee : (Nat.card ι : ℝ) * (c2 H w none - 2 * cLen H w + Real.log n.val) ≤
        d * (Real.log n.val + 2 * thermalC) :=
      mul_le_mul_of_nonneg_left (by linarith [g.thermal.nonpos none, g.thermal.len_lower])
        (Nat.cast_nonneg _) |>.trans (mul_le_mul_of_nonneg_right dim' (add_nonneg (Real.log_nonneg hn)
          (by positivity)))
    rw [change _ g, g.rate, keeps_log c dep, deposit]
    linear_combination x + (T ^ 2 * w) * fee + (T ^ 2 * w / 2) * (heat + he)
  · rw [change _ g]
    linear_combination x + y + (T ^ 2 * w) * heat
  · have fine := c.fine hp (fun i => .inr (hb i).1) (fun i => .inr (hb i).2)
    apply (Levels.state g ht hp hle fine (by intro s hs;cases hs) (by intro s hs;cases hs)).trans
    rw [mul_assoc]
    have : ((n.val : ℝ)⁻¹ ^ (1 / 3 : ℝ)) ≤ ((n.val : ℝ)⁻¹ ^ (1 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hle (by norm_num)
    unfold E tol
    gcongr
    linarith

open _root_.Filter Topology Real in
omit [ThermalAPI] in
lemma choose (d : ℕ) {β : ℝ} (h : 0 < β) : ∃ n : ℕ+, error d n.val ≤ β := by
  let C := (640 + 6 * thermalC) * (d + 1)
  have a : Tendsto (tol d) atTop (𝓝 0) := by
    unfold tol
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).rpow_const
      (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 16))).const_mul C
  have b : Tendsto (fun r => tol d r * log r) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).tendsto_div_nhds_zero.const_mul C
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    unfold tol C
    rw [inv_rpow hr]
    ring
  have c : Tendsto (error d) atTop (𝓝 0) := by
    have z := ((a.mul ((a.const_mul 2).add_const (2 + d * (2 * thermalC)))).add
      (b.const_mul (d : ℝ))).div_const 2
    rw [zero_mul, mul_zero, add_zero, zero_div] at z
    refine z.congr (fun r => ?_)
    unfold error deposit
    ring
  obtain ⟨n, hn, hn'⟩ := (((c.comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds h)).and
    (eventually_gt_atTop (0 : ℕ))).exists
  exact ⟨⟨n, hn'⟩, hn⟩

end Offset
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
