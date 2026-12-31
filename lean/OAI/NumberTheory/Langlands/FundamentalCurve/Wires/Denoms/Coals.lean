module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Kindling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # One-leg gates for the loss example -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Shadow Ground

theorem coals {G : Ground} [G.Places] [G.OrbitRules] {A : Arena G} {k : Type} [Field k]
    {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P} {s : Scores A d.R}
    [s.Play d] [s.Gates d] {F : W.Frame d} (h : F.Good s) : Coals W := by
  intro p r hr
  obtain ⟨_, g, _, hs, hd, _, ha⟩ := s.localGate (OrbitRules.compact (some p))
    (OrbitRules.open_fiber _) le_rfl hr (lt_add_one r)
  obtain ⟨w, c, e⟩ := h.toSound.cover ↑g
  have hc := (h.pres w).strict_iff.mp (e.symm ▸ hs)
  refine ⟨_, c, word_pos w, hc, ?_, ?_⟩
  · intro χ hp
    rw [← (h.pres w).depth _ hc.rat, e]
    exact hd _ hp
  · intro q hq
    have ht : s.StrictAt q ↑(g⁻¹) :=
      ⟨(s.unit _).rat hs.rat, ha _ (by rintro ⟨χ,hp,e⟩; exact hq χ e hp)⟩
    rw [(s.unit _).strictAt (hs.strictAt _), s.rank_unit, ← e, (h.pres w).q _ (hc.strictAt _),
      ← div_eq_mul_inv, div_eq_one_iff_eq (word_pos w).ne'] at ht
    exact ht

