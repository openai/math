module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Placements
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WorldBuilder
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Probes

/-!
# Resolution choices

Shallow uses P = 4m. In deep mode we are guaranteed m is
very large vs T; choose a stage horizon H = 2T + log m, which
both covers the required resolution and is negligible after
normalization by m.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse Real


variable [Scope] [Clock] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR}

omit [Clock] in
private lemma safe_log {b x : HR} (h : Huge x) (g : PowerGap b x) :
    Negligible b (x.log/x) := by
  rw [negligible_iff (div_pos (huge_log h).pos h.pos).ne',inv_div]
  intro m
  have y : PowerGap x.log x := gap_log h
  exact g.not_moderate ((m.pow 2).of_le h.pos.le (by
    rw [div_pow, le_div_iff₀ (pow_pos (huge_log h).pos 2), sq x]
    exact mul_le_mul_of_nonneg_left ((y 2).lt h.pos.le).le h.pos.le))

namespace Round
variable (r : Round M d t shallow κ)
include r

lemma m_pos : 0 < glim t.m := by pulse [r.valid] with v; exact v.box.pos

lemma m_huge : Huge (glim t.m) := r.time.mono (r.long.lt r.m_pos.le).le

lemma prec_huge : Huge (glim t.prec) :=
  r.m_huge.mono (by pulse [r.m_pos] with v; unfold Ticket.prec; linarith)

lemma asphalt (s : shallow) (sup : M.Supply) (laws : Band.Theorem) :
    ∃ L : ∀ [Tick], Stage M, Asphalt L t.prec := by
  obtain ⟨L,w,h⟩ := sup.build_mesh laws (limited_one.lt r.prec_huge).le
  refine ⟨L,w,h,r.prec_huge.pos.le,?_⟩
  rw [show glim t.prec = uf.std 4 * glim t.m by pulse; rfl]
  exact (limited_std 4).moderate.mul (r.mesh s)

lemma rate_gap : PowerGap rate (glim t.T).exp := by
  have g : PowerGap (glim (stops t.T).P) (glim t.T).exp := by
    rw [stops_glim]
    apply powerGap_ex _ r.time.pos
    · have v : glim (Track.stride t.T) / 8 ≼ₙ glim (Track.stride t.T) :=
        leO_of_abs_le (by rw [abs_div]; exact div_le_self (abs_nonneg _) (by norm_num))
      exact v.trans_lt (stride_small r.toSeason)
    · rw [huge_iff]
      intro n; rw [lt_div_iff₀ (by norm_num)]
      apply Limited.lt _ r.stride
      convert limited_std ((n:ℝ)*8) using 1; pulse; rfl
  exact credit.trans (r.tall.trans g)

end Round

structure Depth (t : ∀ [Tick], Ticket) (H : ∀ [Tick], ℝ) : Prop where
  huge : Huge (glim H)
  covers : Often (2*t.T ≤ H)
  rich : PowerGap rate (glim H).exp
  margin : glim t.m ≺ₙ (glim H).exp
  slack : Negligible base (glim ((H + t.cost) / t.m))

lemma Round.depth (r : Round M d t shallow κ) (deep : ¬shallow) :
    ∃ H, Depth t H := by
  let H : ∀ [Tick], ℝ := 2*t.T + log t.m
  have l := huge_log r.m_huge
  have le : glim t.T ≤ glim H := by
    pulse [r.time.pos,l.pos] with p q
    unfold H; linarith
  refine ⟨H,r.time.mono le,?_,r.rate_gap.mono_right
    (leO_of_le (ex_pos _).le (ex_le.mpr le)).moderate,?_,?_⟩
  · pulse [l.pos] with q; unfold H; linarith
  · have a : (glim H).exp = (2*glim t.T).exp * glim t.m := by
      pulse [r.m_pos] with p
      unfold H; rw [exp_add,exp_log p]
    rw [a]
    have u := huge_ex (r.time.mono (show _ ≤ 2*glim t.T by linarith [r.time.pos]))
    simpa using (mul_ltO_mul_right r.m_pos.ne').mpr u.2
  · have u := (r.deep deep).2
    have v : Negligible base (glim (t.T/t.m)) := by
      apply u.mono; apply leO_of_abs_le
      pulse [r.valid,r.time.pos] with q p
      have : 0 < t.cost := by linarith [q.slack,q.box.slack]
      rw [abs_div,abs_div,abs_of_pos p,abs_of_pos (add_pos p this)]
      gcongr; linarith
    have w : Negligible base (glim t.m)⁻¹ := by
      apply v.mono; apply leO_of_abs_le
      pulse [limited_one.lt r.time] with p
      rw [← one_div,abs_div,abs_div,abs_one]; gcongr; exact p.le.trans (le_abs_self _)
    have e := safe_log r.m_huge (not_moderate.mp ((negligible_inv r.m_pos.ne').mp w))
    convert (u.add v).add e using 1
    pulse; unfold H; ring

namespace Ticket
omit [Scope] [Clock]
variable (t : Ticket) (M : Mission) (d : ℕ)

/-- Common amplitude for a transfer test. -/
def amp := 1 / √t.m

/-- Allowance covering step prices, calibration, and final transfer back. -/
def tab := 10 * (M.constant d + t.cost + t.Δ + d*t.span)

lemma amp_sq (p : 0 < t.m) : t.amp^2 = 1 / t.m := by
  rw [amp,div_pow,sq_sqrt p.le,one_pow]

lemma scale (p : 0 < t.m) (x : ℝ) : t.amp^2 * x = x / t.m := by
  rw [amp_sq t p]; ring

end Ticket

namespace Round
variable (r : Round M d t shallow κ)
include r

lemma per_bill : Negligible κ (ink (t.bill d)) := (tiny_ink r.term).mpr r.fee

lemma tab : Often (0 ≤ t.tab M d) := by
  pulse [r.valid,r.one_stride] with v h
  unfold Ticket.tab
  have : 0 < t.cost := by linarith [v.slack,v.box.slack]
  have : 0 < t.span := by linarith [v.span]
  have : 0 < M.constant d := by linarith [M.one_le_constant d]
  have : 0 < t.Δ := by linarith
  positivity

lemma zero_gap : Negligible κ (glim (t.W.err/t.m)) := by
  apply r.fee.mono; apply leO_of_abs_le
  pulse [r.valid,r.one_stride] with v h
  unfold Ticket.bill
  rw [abs_div,abs_div,abs_of_pos (zero_lt_one.trans_le v.box.slack)]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine v.slack.trans (le_trans ?_ (le_abs_self _))
  have : 0 ≤ t.span := by linarith [v.span]
  linarith [show 0 ≤ (d:ℝ)*t.span by positivity]

lemma err : Often (t.W.err ≤ t.m) := by
  pulse [r.m_pos,(r.zero_gap.infinitesimal.lt zero_le_one)] with p q
  exact ((div_lt_one p).mp q).le

lemma bill_bound : Often (t.amp^2 * t.tab M d ≤ 20 * t.bill d) := by
  pulse [r.valid,(limited_std (M.constant d)).lt r.stride] with v u
  rw [Ticket.scale t v.box.pos,Ticket.tab,Ticket.bill,← mul_div_assoc]
  have : 0 ≤ t.span := by linarith [v.span,M.one_le_constant d]
  exact div_le_div_of_nonneg_right
    (by linarith [show 0 ≤ (d:ℝ)*t.span by positivity,v.slack,v.box.slack]) v.box.pos.le

lemma charge : ink (t.amp^2 * t.tab M d) ≼ₙ ink (t.bill d) := by
  have p : 0 ≤ ink (t.amp^2 * t.tab M d) := by
    apply ink_nonneg; pulse [r.tab] with h; positivity
  apply leO_iff.mpr
  refine ⟨20, ?_⟩
  rw [abs_of_nonneg p]
  calc
    _ ≤ ink (20 * t.bill d) := by apply ink_le; pulse [r.bill_bound]; exact id
    _ = uf.std 20 * ink (t.bill d) := ink_std_mul ..
    _ ≤ _ := by
      rw [show uf.std 20 = (↑(20:ℕ):HR) by pulse; rfl]
      gcongr; exact le_abs_self _

lemma trivial_case (z : Often (M.value d t.p t.j = 0)) : Landed M d t κ := by
  refine ⟨fun [Tick] => t.W.err,r.zero_gap,?_⟩
  pulse [r.valid,z] with v z
  unfold Ticket.Cheap
  rw [z]
  exact Bonus.thin_zero v.box _ _

end Round
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
