/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Polaris
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Rule
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Slack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Pairing
variable (h : z.Pairing s t p k)
include h

lemma joint_sea {i} (l : i ≤ 8) :
    z.sea ≤ z.stroke i ◃ z.joint (p := p) s t := by
  have hs := h.low; have ht := h.high; have hp := h.has
  refine le_trans ?_ (z.stroke_anti l _)
  have b := z.earth_joint (p := p) s t
  rw [sea_formula]
  refine sup_le ((Wind.mono _ b).trans (h.joint_vs (fun c y => ?_))) (Wind.mono _ b)
  have k : z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  trop [y.pitch ht,z.beats_full p c,z.ask_approx hp s,z.ask_approx hp t]

lemma joint_extra {x j} (hx : z.Width x) (m : z.Digits p j x)
    (l : z.G.res ((s.t+t.t)*p.log) < z.G.res x) :
    ∃ a, 0 < a ∧ ∃ d : z.Pulse p, z.Plays d a ∧
      z.ballast j ◃ z.joint s t ≤ z.gust d ◃ z.joint s t := by
  have hs := h.low; have ht := h.high; have hp := h.has
  let a := (x - (s.t+t.t)*p.log) / t.b
  have pos : 0 < z.G.res a := by unfold a; rtrop
  have b : a*t.b ≤ₐ[z.G.v] z.fare p j - (z.ask p s + z.ask p t) := by
    unfold a; rw [div_mul_cancel₀ _ t.b_pos.ne',add_mul]
    trop [m.approx,z.ask_approx hp s,z.ask_approx hp t]
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by unfold a; trop) pos b
  exact ⟨_,pos,d,u,h.joint_vs r⟩

lemma stroke_slits :
    z.stroke 1 ◃ z.plain (p := p) s ≤ z.slit s t ∧
    z.stroke 1 ◃ z.plain (p := p) t ≤ z.slit t s := by
  have hs := h.low; have ht := h.high; have hp := h.has
  refine h.slits_u (fun c y => ?_)
  trop [z.beats_one p c,y.pitch ht,z.ask_approx hp s,z.ask_approx hp t]

lemma stroke_free :
    z.stroke 1 ◃ z.freejoint (p := p) s t ≤ z.joint s t := by
  refine ((z.stroke 1).mono h.split.polaris_onto).trans ?_
  rw [Wind.sup,← Wind.send_blow]
  refine sup_le (z.gust_le ..) ?_
  rw [Rod.send_iff,← Rod.pull_iff,h.split.pull_polaris]
  exact h.stroke_slits.1

lemma stroke_roof :
    z.stroke 2 ◃ z.freejoint (p := p) s t ≤ z.stroke 2 ◃ z.joint s t ⊔ z.earth :=
  (z.stroke_anti (show 1 ≤ 2 by norm_num) _).trans
    (h.stroke_free.trans (h.split.joint_roof _))
end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
