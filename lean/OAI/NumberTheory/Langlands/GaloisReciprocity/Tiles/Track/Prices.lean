module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Depth

/-!
# Pricing frame, edge and destination tests within a round
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Literal Logic.Langlands.Pulse Real

section
variable {t : Ticket} {M : Mission} {d : ℕ} (v : t.Valid M d) (h : 1 ≤ t.Δ)

private def cap (t : Ticket) (M : Mission) (d : ℕ) : ℝ := M.constant d + d*(2*t.span)

include v

private lemma positive : 0 ≤ t.cost := by linarith [v.box.slack,v.slack]

include h

private lemma cap_nn : 0 ≤ cap t M d := by
  have : 0 ≤ t.span := by linarith [v.span]
  have : 0 ≤ M.constant d := by linarith [M.one_le_constant d]
  unfold cap; positivity

private lemma budget :
    t.W.err + cap t M d + cap t M d + (2*t.cost + t.Δ) ≤ t.tab M d := by
  have : 0 ≤ (d:ℝ)*t.span := mul_nonneg (Nat.cast_nonneg _) (by linarith [v.span])
  unfold Ticket.tab cap
  linarith [M.one_le_constant d,v.slack,positive v]

private lemma probe {c : Band} (hc : M.load d c ≤ cap t M d)
    {z : ℝ} (hz : z ≤ 2*t.cost) :
    Probe M d t.W (t.arena M d).start c t.bonus.u z (t.tab M d) := by
  have load : M.load d (t.arena M d).start = M.constant d + d*t.z := by
    change M.constant d + d*|-t.z| = _
    rw [abs_neg,abs_of_nonneg Ticket.z_nonneg]
  rcases v.offset with e|e
  · refine .inl ⟨v.bonus.bound, ?_⟩
    have : M.load d (t.arena M d).start ≤ cap t M d := by
      rw [load, cap]
      gcongr; linarith [v.span]
    linarith [budget v h]
  · refine .inr ⟨fun i => (e i).trans ?_, by linarith [budget v h,cap_nn v h]⟩
    rw [load]; gcongr; exact v.shot.2

end

namespace Round
variable [Scope] [Clock] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR} (r : Round M d t shallow κ)
include r

variable {b c : ∀ [Tick], Band} {p : ∀ [Tick], Nat.Primes}

lemma price (hb : Docked (2*t.span) b) :
    Often (M.load d b + t.Δ ≤ t.tab M d) := by
  pulse [r.valid,r.one_stride,hb.load M d] with v h h'
  change M.load d b ≤ cap t M d at h'
  linarith [positive v, v.box.slack, budget v h, cap_nn v h]

lemma test (hb : Docked (2*t.span) b) (hc : Docked (2*t.span) c)
    (hp : Often ((t.arena M d).near p)) :
    Often (Test M d t.W t.prec b c p (t.tab M d)) := by
  pulse [r.valid,r.one_stride,hb.load M d,hc.load M d,hp] with v h x y p
  refine ⟨p.1,_,positive v,?_,p.2⟩
  change M.load d b ≤ cap t M d at x
  change M.load d c ≤ cap t M d at y
  linarith [positive v, budget v h]

lemma probe_test (hc : Docked (2*t.span) c)
    (hp : Often ((t.arena M d).small p)) :
    Often (ProbeTest M d t.W t.prec (t.arena M d).start c t.bonus.u p (t.tab M d)) := by
  pulse [r.valid,r.one_stride,hc.load M d,hp] with v h y p
  exact ⟨p.1,_,v.bonus.mem,_,positive v,probe v h y (by linarith [positive v]),p.2⟩

lemma record :
    Often (Record M d t.W (t.arena M d).start (t.arena M d).right
      t.bonus.u t.D (t.tab M d)) := by
  pulse [r.valid,r.one_stride,r.placed_right.load M d] with v h y
  exact ⟨v.bonus.inj,v.bonus.mem,2*t.W.err,by linarith [v.box.slack],
    probe v h y (by linarith [v.slack]),v.bonus.double⟩

end Round
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
