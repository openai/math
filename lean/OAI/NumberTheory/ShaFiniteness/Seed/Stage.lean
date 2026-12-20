module

public import OAI.NumberTheory.ShaFiniteness.Seed.Prep
import OAI.NumberTheory.ShaFiniteness.Seed.Release

/-!
# Main stage producing a point

At the common degree J, given tight spanning, carry out harvest
and optional division, with the final field bounds.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

def block (u : Param) (k : ℕ) : ℕ :=
  Param.pow2Aux (u.t * k)

@[money_add block] lemma block_eq (u : Param) (k : ℕ) :
    (block u k : ℝ) = u.X ^ k := by
  unfold block Param.X
  rw [(Param.pow2Aux _).property, pow_mul, Nat.cast_pow, u.r_eq]

/-- The degree for the first sparse section. -/
@[money_unfold] def firstDeg (u : Param) : ℕ := block u 30000

/-- The degree for the global section. -/
@[money_unfold] def stageDeg (u : Param) : ℕ := 8 * firstDeg u

lemma stageDeg_min (u : Param) : 3 ≤ stageDeg u := by money

variable {E : Geo} {S : Finset Nat.Primes} {u : Param} {p q : Nat.Primes}
  {M : ℕ} {T : Twist E} {c : ℝ} {U : Pt}
  {K : Amb} [NumberField K]

lemma Game.stageDeg_le (h : Game E S u p M T c q U) : stageDeg u ≤ p.val := by
  money only [h.low, p.property.pos]

private lemma stage_budget (h : Game E S u p M T c q U)
    (r : Ready S u p T U K) {b : ℝ} (hb : 1 ≤ b) :
    log (stageDeg u) + (adelicCost K + (3*log p.val + 3*log q.val)) +
      1e6 * stageDeg u * b ≤ stageDeg u * (1e9 * b) := by
  grw [r.cost, h.high, h.qsmall]
  money only [hb]

private lemma stage_disc (h : Game E S u p M T c q U)
    (r : Ready S u p T U K) {b : ℝ} (hb : b ≤ u.P)
    {n : ℕ} (hn : log n ≤ log u.D) :
    2 * (2*(c * stageDeg u + stageDeg u * (1e9 * b)) + (adelicCost K + 1) +
      (log (stageDeg u) + log (finrank ℚ K))) +
      ∑ s ∈ S, (log s.val + 2*log n) ≤ u.P ^ 900 := by
  have : 0 ≤ log u.D := log_nonneg (Nat.one_le_cast.mpr u.D_pos)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  grw [h.csmall, hb, r.cost, r.deg, h.logs, hn, h.card]
  money (mode := 1) (budget := 500000) only

variable [Pads]

private lemma stage_fine (h : Game E S u p M T c q U)
    (r : Ready S u p T U K) {L : Amb} [NumberField L] {X : Pt}
    (hKL : K ≤ L) (hd : T.Defined L X) (hu : Unram L p)
    {n : ℕ} [NeZero n] (hn : log n ≤ log u.D)
    (hdeg : finrank ℚ L ≤ (n^2 * stageDeg u) * finrank ℚ K)
    (hr : rdLog L ≤ u.P ^ 900) :
    Fine E S u p T L X := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hj : (stageDeg u : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le (stageDeg_min u))).ne'
  have hm : (↑(n^2 * stageDeg u) : ℝ) ≠ 0 := by push_cast; exact mul_ne_zero (pow_ne_zero _ hn') hj
  have hl : log (↑(n^2 * stageDeg u) : ℝ) ≤ 2 * log u.D + log (stageDeg u) := by
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (pow_ne_zero _ hn') hj, log_pow, Nat.cast_ofNat]
    gcongr
  refine ⟨hd, r.grid.trans (Defined.mono hKL), hu, ?_, hr, fun s hs e => ?_⟩
  · apply (log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hdeg)).trans
    rw [Nat.cast_mul, log_mul hm (Nat.cast_pos.mpr finrank_pos).ne']
    grw [hl, r.deg]
    money only
  · apply (Pads.localDiff_extension e hKL hdeg).trans
    grw [r.exc s hs, h.log_le hs, hl]
    money only

lemma Game.stage (h : Game E S u p M T c q U)
    (r : Ready S u p T U K)
    {n k : ℕ} [NeZero n] (hn : n ≤ u.D)
    (hclean : ∀ s ∉ S, ¬ s.val ∣ n)
    {ι : Type} [Fintype ι] {t : ι → Pt}
    (hi : Function.Injective t) (ht : ∀ i, t i ∈ grid u.D)
    (hk : k ≤ stageDeg u) (hcard : Fintype.card ι * k + 2 ≤ stageDeg u)
    {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ u.P)
    (hs : TightSpan E K (pins (p := p) T U n t) k (stageDeg u)
      (1e6 * stageDeg u * b)) :
    ∃ (L : Amb) (_ : NumberField L) (X : Pt),
      Fine E S u p T L X ∧
      height E X ≤ 2 * (exp (-u.P) + 1e9 * b / (n:ℝ)^2) ∧
      ∀ i, Often L ((k:ℝ) / stageDeg u) (fun e : Pad p =>
        E.rho (.fin e) (n • (X - T.ctr e) - t i) < 1) := by
  have hd := good_not_dvd_D h.pgood u
  have marks := marks_pins r.defined n hd r.grid hi ht
  obtain ⟨P,hP⟩ := harvest h.pgood h.qgood h.ne marks
    (hk.trans h.stageDeg_le) hd r.grid (by money only) hcard
    ((by decide : Even 8).mul_right _) hs (stage_budget h r hb)
  obtain ⟨L,_,X,hKL,hX,hu,hdeg,hr,hht,ho⟩ :=
    hP.release r.unram h.cheap (stageDeg_min u) r.defined S h.good h.clean hclean
  have hl := log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_le.mpr hn)
  exact ⟨L,inferInstance,X,stage_fine h r hKL hX hu hl hdeg
    (hr.trans (stage_disc h r hb' hl)), hht.trans (by grw [h.tiny]), ho⟩

end Seed
end OAI.NumberTheory.ShaFiniteness
