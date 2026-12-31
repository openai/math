module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pre
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Spring.Bill
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Lip
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Affording the jet sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {L : ℝ} {t : Tape B.P L} (r : Spring B t)

variable (Z : Gate L)

private theorem spread (d m u : ℝ) (hm : 0 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, η * u < ε ∧
      ∀ {a b c e : ℝ}, |a-c| < η → b-η < e → a*d + m*b - ε ≤ c*d + m*e := by
  obtain ⟨η, hp, h⟩ := exists_pos_mul_lt he (|d| + m + |u|)
  rw [mul_comm] at h
  refine ⟨η, hp, ?_, ?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_abs_self u).trans (le_add_of_nonneg_left (show 0 ≤ |d| + m by positivity))) hp.le) h
  intro a b c e sl sr
  have : (a-c)*d ≤ η*|d| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right sl.le (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_left sr.le hm, mul_nonneg hp.le (abs_nonneg u)]

open Valise

variable [B.R.Coherent] {A : B.R.N} {Y : NC A}

theorem pre_price (h : Member D A Y) (ry : (B.R.ofN A).Rational Y) :
    Priced (out t C Z A) (fun n => (pre s r n).jet Z Y) (bill t Z Y) := by
  intro ε he
  have m := mul_nonneg r.ph.tape.mult_pos.le (Z.1.profile (G := Unit)).moment_nonneg
  rw [Box.moment_profile] at m
  obtain ⟨η, hp, small, calc'⟩ := spread (slot t Z).deg _ (slot t Z).rank m he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (s.price h ry hp)] with n hn
  obtain ⟨X, hx, rx, nd, bill⟩ := hn
  refine ⟨r.send Z X, ?_, ?_⟩
  · simp only [pre]
    rw [r.dist_send Z (s.scalar n h) hx]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right nd.le (B.R.rank_nonneg _)) small
  · change _ ≤ ((B.R.ofN (A ⊗ₒ C)).tensor (slot t Z)).d _
    rw [r.degree Z hx rx, EReal.coe_le_coe_iff]
    apply calc' _ bill
    rw [← s.rank_corr n h]
    exact lt_of_le_of_lt (abs_rk_sub_le_rdist ..) nd

theorem pre_fits (h : Member D A Y) :
    Fits (out t C Z A) (fun n => (pre s r n).jet Z Y) := by
  intro ε he
  obtain ⟨η, hp, small⟩ := exists_pos_mul_lt (half_pos he) (slot t Z).rank
  rw [mul_comm] at small
  obtain ⟨X, hx, rx, nd⟩ := h.code s.cover hp
  obtain ⟨c, hc⟩ := (pre_price s r Z hx rx).fits _ (half_pos he)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨V, e, d⟩ := hn
  refine ⟨V, (dist_triangle _ _ _).trans_lt (add_halves ε ▸ add_lt_add ?_ e), d⟩
  simp only [pre]
  rw [r.dist_send Z (s.scalar n h) (s.scalar n hx)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((s.lip n h hx).trans nd.le)
    (B.R.rank_nonneg _)) small

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
