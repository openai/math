module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Action
public import OAI.NumberTheory.ShaFiniteness.Terminal.Probe
public import OAI.NumberTheory.ShaFiniteness.FS.SendMotion
public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Reduction test on a horizontal event

Construction from the degree rebate of a Link comparing reduction after
a (possibly varying) gate to reduction without a gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Terminal Stage

namespace WC.Bundle
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

lemma loss_rebate {A : W.Bundle} {X Y} (hx : A.Good X) (hy : A.Good Y)
    (s : Finset V) (d : ℝ) :
    A.price X + A.price Y + ∑ v ∈ s, wt v * loss (A.trace v d) X Y ≤
      A.price (X ⊓ Y) + A.price (X ⊔ Y) := by
  have h := Sound.rebate A.integral_id X Y s (fun v => loss (A.trace v d) X Y)
    (fun v _ => ⟨_,d,A.spec_id v,by simp [Spec.defect, loss, A.bar_id]⟩)
  rw [Obj.Hom.id_comap, Obj.Hom.id_map, WithBot.coe_zero, add_zero, hx.price, hy.price,
    (hx.inf hy).price, (hx.sup hy).price] at h
  simpa only [← WithBot.coe_add, WithBot.coe_le_coe] using h

lemma lattice_good (A : W.Bundle) : IsSublattice {x | A.Good x} :=
  ⟨fun _ h _ => Good.sup h, fun _ h _ => Good.inf h⟩

end WC.Bundle

namespace Assembly

structure Event (u : Param) (D : Script) (p : Nat.Primes) where
  ev : Finset (FinEmb D.K p)
  gate : FinEmb D.K p → Gate
  mass : D.g ≤ ev.card * (2 * u.X ^ 40)

namespace Event
variable {u : Param} {D : Script} {p : Nat.Primes} (E : Event u D p)
variable (S : Cabinet D) (d : ℝ)

lemma card_pos : 0 < (E.ev.card : ℝ) := by
  have := u.X_pos
  exact pos_of_mul_pos_left (D.g_pos.trans_le E.mass) (by positivity)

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

end Event
end Assembly
end OAI.NumberTheory.ShaFiniteness
