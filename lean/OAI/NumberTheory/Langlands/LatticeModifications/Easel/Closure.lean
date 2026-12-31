module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Contract
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Alignment
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Sitting
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Shrink
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Punch
import OAI.NumberTheory.Langlands.RotorKit

/-!
# Three-tone vacuum
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


open Vacuum Dust Filter
open scoped Topology

namespace Scheme

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
  {S : Scheme} {D E : Deck U} {t : Tempo U}
  {r : I → RateCard} {c : ∀ i, Cost (N i)} {w : ∀ i, Weave (N i) Badge}
  {vol : (Col → ℝ) → ℝ}

lemma coat (k : S.Can E) (i) : S.Coat (E.kit i).tokens := by
  have e (b) (z : ∀ p ∈ E, S.tone p.name ≠ b) :
      ∀ x ∈ (E.kit i).tokens, S.tone x.addr.lane ≠ b := by
    intro x m
    obtain ⟨p,a,g⟩ := Tray.lane_token m
    obtain ⟨q,u,rfl⟩ := Finset.mem_image.mp a
    rw [← g]; exact z q u
  exact Or.imp (e _) (e _) k

attribute [local instance] rotorKit

lemma positive (h : S.Primed D t r c w vol) (s : E ⊆ D) (e : S.Can E) :
    Positive U E.kit S.face (fun i => S.scale (t.design.seq i) (r i))
      (fun i => S.book (t.design.seq i) (w i)) c vol := by
  refine ⟨h.continuous,?_⟩
  obtain ⟨w₀,V,θ,T₀,T,k,z,v,m⟩ := h.traces
  intro R ε d ep dp
  let j : Job := ⟨max R 1, ε / 5, d, T₀, by positivity, by positivity, dp⟩
  refine ⟨_,j.ηpos,j.count,?_⟩
  rw [show ε = 5*j.e by change _ = 5*(ε/5); ring]
  obtain ⟨δ,u,b⟩ := alignment j V z
  have ch := h.choir
  have frozen : D.epoch.Frozen t.design.seq := by
    obtain ⟨a,x⟩ := ch.nonempty
    exact ch.tempo a x ▸ ch.valid.design_frozen x
  apply D.epoch.eventually_iff.mpr
  filter_upwards [v.eventually b,ch.legible,ch.fine T (g_pos j),
    ch.lot_drift.eventually (gt_mem_nhds u), ch.lot_drift.eventually (gt_mem_nhds one_pos),
    m,D.epoch.eventually_iff.mp k,D.epoch.eventually_iff.mp h.stock,ch.valid.sync,frozen]
    with i b p f y x m k a sy fr
  have stock : ∀ᶠ l in (D.epoch.inn i).f, Installation (D.tray i).badges (c l) (w l) := by
    filter_upwards [a,sy] with l a sy; rwa [sy.badges]
  have sess := session p (by exact_mod_cast x.le) f (b _ _ p y) m.2 m.1 k stock
  filter_upwards [sess,sy,fr] with l sess sy fr
  rw [fr]
  exact checks_mono (le_max_left ..) (sess.reprint
    (shrink (Deck.kit_mono ch.valid s l) sy.symm) (coat e l)).checks

end Scheme

public theorem PaintLaw.proved : PaintLaw where
  valid := Scheme.Legible.valid
  writes := Scheme.Legible.writes
  positive := Scheme.positive

end OAI.NumberTheory.Langlands.LatticeModifications.Easel
