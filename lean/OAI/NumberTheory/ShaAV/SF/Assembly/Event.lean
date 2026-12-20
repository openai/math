module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Assembly.Event

/- Modified from ShaFiniteness.Assembly.Event; see also credits in ShaFiniteness. -/

/-!
# Reduction test on a horizontal event

Construction from the degree rebate of a Link comparing reduction after
a (possibly varying) gate to reduction without a gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Terminal Stage

namespace Assembly

/-- Horizontal event, choice of gate per leg, and lower bound on event size. -/
structure EventV (u : ParamV) (D : Script) (p : Nat.Primes) where
  ev : Finset (FinEmb D.K p)
  gate : FinEmb D.K p → Gate
  mass : D.g ≤ ev.card * (2 * u.P / u.X ^ 60)

namespace EventV
variable {u : ParamV} {D : Script} {p : Nat.Primes} (E : EventV u D p)
variable (S : Cabinet D) (d : ℝ)

lemma card_pos : 0 < (E.ev.card : ℝ) := by
  exact pos_of_mul_pos_left (D.g_pos.trans_le E.mass) (by money)

lemma ne : E.ev.Nonempty := Finset.card_pos.mp (by exact_mod_cast E.card_pos)

lemma rebate {x y} (hx : (S.V d).Good x) (hy : (S.V d).Good y) :
    let ht := fun z => - (S.V d).price z
    ∑ i ∈ E.ev, loss ((S.V d).trace ⟨p,i⟩ u.P) x y ≤
      D.g * ((ht x + ht y) - (ht (x ⊓ y) + ht (x ⊔ y))) := by
  let v : FinEmb D.K p ↪ FinPlace D.K := ⟨fun i => ⟨p,i⟩, by intro; simp⟩
  have h := WC.Bundle.loss_rebate hx hy (E.ev.map v) u.P
  simp only [Finset.sum_map, Script.wt, ← Finset.mul_sum] at h
  dsimp only
  rw [← inv_mul_le_iff₀ D.g_pos]
  linarith! only [h]

def probe : Probe.{1,1} {z | (S.V d).Good z} E.ev where
  lattice := (S.V d).lattice_good
  bot_mem := (S.V d).good_bot
  top_mem := (S.V d).good_top
  ne := E.ne
  g := D.g
  hn := D.g_pos.le
  ht x := - (S.V d).price x
  nn {x} hx := by
    have h := (S.neutral d).le x
    rw [WC.Bundle.Good.price hx] at h
    exact neg_nonneg.mpr (WithBot.coe_le_coe.mp h)
  ht_bot := by rw [(S.V d).price_bot, neg_zero]
  ht_top := by rw [(S.V d).price_top, (S.neutral d).mass, neg_zero]
  M i := ((S.V d).bar ⟨p,i⟩ u.P).Cut
  q i := (S.V d).trace ⟨p,i⟩ u.P ∘ S.sendMotion d (E.gate i)
  r i := (S.V d).trace ⟨p,i⟩ u.P
  p := u.P
  pos := u.P_pos
  gradeR i := (S.V d).grade_trace _ u.P_pos.le
  gradeQ i := by
    simpa only [mul_one] using ((S.V d).grade_trace ⟨p,i⟩ u.P_pos.le).comp
      (S.sendMotion d (E.gate i)).embed.toGrade
  inv i _ _ _ _ := by
    refine (S.send_gate_integral d (E.gate i)).dist_trace_map
      (S.send_gate_integral d (E.gate i)⁻¹) (fun x => ?_) _ u.P_pos.le _ _
    change (S.send (Op.gate ((E.gate i)⁻¹)) d d * S.send (Op.gate (E.gate i)) d d) x = _
    rw [← S.send_gate_mul, inv_mul_cancel, S.send_gate_one]
    rfl
  rebate := E.rebate S d

lemma free {x y} (hx : (S.V d).Neutral x) (hy : (S.V d).Neutral y)
    (h : ∀ i ∈ E.ev, S.sendMotion d (E.gate i) x = y) :
    (E.probe S d).link.Free x y :=
  (E.probe S d).free hx.good hy.good
    (neg_eq_zero.mpr hx.price) (neg_eq_zero.mpr hy.price)
    (fun i hi => congrArg ((S.V d).trace _ _) (h i hi))

end EventV
end Assembly
end OAI.NumberTheory.ShaFiniteness
