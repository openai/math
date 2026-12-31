module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Cash
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepLit

/-!
# Deep sheets give direct access
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Literal Logic.Langlands.Pulse Real


namespace Round

open Analysis.Langlands

variable [Scope] [Clock] {M : Mission} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR}
  {H : ∀ [Tick], ℝ}
  (r : Round M M.d t shallow κ) (d : Depth t H)
include r d

private lemma slack :
    Negligible base (glim (t.amp^2 * (H + t.W.err))) := by
  apply d.slack.mono
  apply leO_of_le
  · pulse [r.valid,d.huge.pos] with v p
    have := zero_lt_one.trans_le v.box.slack
    positivity
  · pulse [r.valid] with v
    rw [t.scale v.box.pos]
    gcongr
    · exact v.box.pos.le
    · exact v.slack

omit r in
private lemma upper : glim t.prec ≺ₙ (glim H).exp := by
  rw [show glim t.prec = uf.std 4 * glim t.m by pulse; rfl]
  exact (limited_std 4).mul_ltO d.margin

private lemma lower : glim H ≺ₙ glim t.prec := by
  have g := (r.slack d).infinitesimal
  rw [← infinitesimal_div r.prec_huge.pos.ne']
  apply g.mono
  refine leO_of_le (div_nonneg d.huge.pos.le r.prec_huge.pos.le) ?_
  pulse [r.valid,d.huge.pos] with v p
  rw [t.scale v.box.pos]
  exact div_le_div₀ (by linarith [v.box.slack]) (by linarith [v.box.slack])
    v.box.pos (by unfold Ticket.prec; linarith [v.box.pos])

private lemma abyss (sup : M.Supply) (laws : Band.Theorem)
    {S : ∀ [Tick], Sheet M} {k : ℝ}
    (good : Often (S.Valid k t.W t.prec)) :
    ∃ L : ∀ [Tick], Stage M,
      Abyss L H t.prec ∧ Paper k L (exp (3*H)) t.W t.prec S := by
  obtain ⟨K,_,L,w,h⟩ := sup.build_deep laws d.huge
  have g := (upper d).lt (ex_pos _).le
  have le : Often (t.prec ≤ exp (3*H)) := by
    pulse [g,d.huge.pos] with g p
    exact g.le.trans (exp_le_exp.mpr (by linarith))
  exact ⟨L, ⟨d.huge,d.rich,⟨K,h⟩,r.lower d,upper d⟩,
    w, good, le, r.prec_huge.mono (by pulse [le]; exact id)⟩

omit d in
lemma dark [DeepLit] (sup : M.Supply) (laws : Band.Theorem)
    (pressure : Pressure) (w : Contest M M.d t shallow κ) (neg : ¬shallow)
    {S : ∀ [Tick], Sheet M} {k : ℝ}
    (law : Law M M.d k) (good : Often (S.Valid k t.W t.prec)) :
    Landed M M.d t κ := by
  obtain ⟨H,d⟩ := r.depth neg
  obtain ⟨L,y,p⟩ := r.abyss d sup laws good
  have size : Often (log (Nat.card t.bonus.V) ≤ t.prec ∧ ∀ v, |t.bonus.u v| ≤ 1) := by
    pulse [r.valid,r.err,r.m_pos] with v e g
    exact ⟨by unfold Ticket.prec; linarith [v.bonus.size],v.bonus.bound⟩
  obtain ⟨q,u⟩ := DeepLit.light law y p size
  let a : ∀ [Tick], Setup S t.bonus.V ((S.Body t.bonus.V).prod q) :=
    ⟨t.amp,.left ..⟩
  have s : Desk M.d t shallow κ k L _ a := ⟨r,law,p,by pulse; rfl⟩
  have room : ∀ [Tick], a.Room q := fun [_] => ⟨_, Port.apart _ _⟩
  apply s.redeem pressure w _ (fun _ h => (neg h).elim)
  constructor
  · intro _ h
    have e : glim (2*t.span) ≤ glim H := by
      pulse [r.valid,d.covers] with v d; linarith [v.range]
    exact (u s.tune room (r.slack d) (h.mono e)).1
  · have e : glim (2*t.T) ≤ glim H := by pulse [d.covers]; exact id
    exact (u s.tune room (r.slack d) (r.placed_left.mono e)).2

end Round
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
