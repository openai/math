module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Pressure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# Pressure tests via spanning bands
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Langlands

open Langlands.ArithmeticIntersections Langlands.TimeGroup _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  [L.CompactLaws] [SecondCountableTopology L.K]
variable {x : L.CompactPt} {d : L.CompactPt → ℝ} {f : Profile L.K}
variable {r q C b s u : ℝ}

theorem Pressure.of_spanSafe (hm : Measurable d) (hn : 0 ≤ d) (hb : ∀ y, d y ≤ b)
    (hsafe : Contact.SpanSafe (Place.ratEquiv.symm x.label).period r q C)
    (hs : 0 ≤ s)
    (h : ∀ a, 0 < f a → a.1.toAdd ∈ Set.Icc u (u+r) ∧
      C * f a + s / (q * scale a) ≤ d (a • x)) :
    Pressure x d f s := by
  obtain ⟨E, U, _, hE, hU, he⟩ :=
    hsafe.pressure x.hasPeriod_stab hs hm hn hb h
  refine ⟨U, E, he, hU.ge, ?_⟩
  rw [hE]
  exact .of_forall (Set.indicator_le_self' (fun y _ => hn y))

/-- Typical application: on a compact sector strictly inside the requested duration,
pressure holds for all identity-focus tests sufficiently thin. -/
theorem Pressure.eventually (hm : Measurable d) (hn : 0 ≤ d) (hb : ∀ y, d y ≤ b)
    (hs : 0 ≤ s) {t} (ht : s < t)
    {S : Set L.CompactPt} {v} (hv : ∀ x ∈ S, x.label = v)
    (h : ∀ᶠ a : L.Z in 𝓝 1, ∀ x ∈ S, t ≤ d (a • x)) :
    ∀ᶠ f in Profile.thin L.K, ∀ x ∈ S, Pressure x d f s := by
  have ht' : 0 < t := hs.trans_lt ht
  obtain ⟨q, hq, hq'⟩ := exists_between ((div_lt_one ht').2 ht)
  have hq0 : 0 < q := lt_of_le_of_lt (by positivity) hq
  have hs' : s / q < t := (div_lt_comm₀ hq0 ht').2 hq
  obtain ⟨C, hC⟩ := Contact.exists_spanSafe (Place.ratEquiv.symm v).period_nonneg 2 hq0 hq'
  let c := (t - s / q) / 2 / C
  have hc : 0 < c := div_pos (half_pos (sub_pos.mpr hs')) hC.pos
  have hct : C * c + s / q < t := by
    dsimp [c]
    rw [mul_div_cancel₀ _ hC.pos.ne']
    linarith
  have hc' : ∀ᶠ a : L.Z in 𝓝 1, C * c + s / (q * scale a) < t := by
    refine (continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.mul continuous_scale.continuousAt) ?_)).eventually (gt_mem_nhds ?_)
    · simpa using hq0.ne'
    · simpa using hct
  have htau : ∀ᶠ a : L.Z in 𝓝 1, a.1.toAdd ∈ Set.Icc (-1) (-1+2) :=
    continuous_fst.toAdd.continuousAt.eventually (Icc_mem_nhds (by simp) (by norm_num))
  apply Profile.eventually_thin.mpr
  refine ⟨_, h.and (hc'.and htau), _, hc, ?_⟩
  intro f hf x hx
  rw [Profile.thin_one] at hf
  apply of_spanSafe (u := -1) hm hn hb (hv x hx ▸ hC) hs
  intro a ha
  have hh := hf.1 (show a ∈ Function.support f from ha.ne')
  exact ⟨hh.2.2, le_trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hf.2 a) hC.pos.le) _)
    (hh.2.1.le.trans (hh.1 x hx))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
