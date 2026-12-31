module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Production
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Pass
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Trade
import OAI.NumberTheory.Langlands.BandGrid

/-!
# Final certificate assembly

The main theorem here reduces certification to production and
passage plus meter and sensor transfer inputs.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Real Filter

/-- Assembly step. -/
theorem assemble
    (energy : ∀ M : Mill, ∀ i, Fine (M.net.b i))
    (full : ∀ M : Mill, Chain.FullPrice M.net.dst M.a.p)
    (law : ∀ M : Mill, M.net.Law)
    (tickets : ∀ᶠ R in atTop, ∀ M : Mill, M.R = R →
      (∀ K f, (M.desk K f).Tickets) ∧ (∀ f, (M.desk ⊥ f).WideTickets))
    (produce : Production)
    (pass : Pass) :
    CertificationAPI := by
  obtain ⟨C,hC,h⟩ := produce
  refine ⟨C,hC,?_⟩
  filter_upwards [h, tickets, eventually_gt_atTop 0] with R h t hR
  intro K
  filter_upwards [h K, eventually_gt_atTop 0] with k hk hkpos
  intro P s D emb a Z ι fi v w za ts f ha hv paid hbase lawZoom lawTarget card valid pos
    pa qa qv ca J u M H n
  dsimp only
  intro span pieces many hM hV hkn hB hH hH'
  obtain ⟨base,lawBase⟩ := hbase
  have hpos : 0 < H :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hH) pos.le
  let m : Mill := {
    P, s, D, emb, a, Z, ι, v, w, ha, hv, paid, base, card, valid, pos, R
    zoom := za
    target := ts
    law_base := lawBase
    law_zoom := lawZoom
    law_target := lawTarget
    anchor_le := qa
    target_le := qv
    δ := δ R H
    nonneg := by unfold δ; positivity
  }
  have : FineWeb m.net.web :=
    ⟨Network.calibrate (law m) m.nonneg (fun i => (energy m i).meter), energy m⟩
  let τ : Q →+* m.P := GField.incl bot_le
  let S := m.desk K f
  let T := m.desk Q τ
  have ha : S.Armed := ⟨m.ready K f ca, (t m rfl).1 _ _⟩
  have allow : S.Allows J := by
    rcases many with all|one
    · left
      rintro (_|i)
      · exact ca
      · exact all i
    · exact .inr one
  have high : T.High := by
    have clean : Slots.Uncolored Q ((m.emb m.a).comp τ) :=
      fun a b _ => subsingleton_Q_G.allEq a b
    refine ⟨⟨m.ready Q τ clean,(t m rfl).1 _ _⟩,(t m rfl).2 _,?_⟩
    rintro (_|i)
    · exact m.law_zoom.high _
    · exact (m.law_target i).high _
  have covers : T.Covers S := by
    rintro (_|i) g a b n h
    · exact m.law_zoom.cast ..
    · exact (m.law_target i).cast ..
  obtain ⟨L,L'⟩ := hk m.net.web S T J u M H n ha high covers (full m)
    rfl m.pos rfl pa span pieces allow hM hV hkn hB hH hH'
  have short : J.span ≤ 1/2 := by
    apply (Band.span_mono span).trans
    have hs : u-1/8 < u := by linarith
    rw [Band.span,Band.left_Ico hs,Band.right_Ico hs]; linarith
  exact ⟨pass m.net (law m) K S J H k n n le_rfl _ ha.toReady hpos hkn short L,
    fun r hr hk e => pass m.net (law m) K S J H k n r hr _ ha.toReady hpos hk short (L' r hr hk e)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
