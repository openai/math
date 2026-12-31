module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousScope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Proving simultaneous scope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections Arith Tower

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}

open Jet

variable [SlotAPI] [SetupAPI] [PNT.PrimeTheorem] [HaveTiltTrick]

theorem slotTheoremAxes : SlotTheoremAxes where
  whole ht hf b _ hw :=
    ((ht.trivial_phase Unit).jetSetup.slotLaws hf).ev_epic hw
  regular {B} _ {T} _ {L t l} hl q b {f} hf hb {w} hw := by
    have h := hl.phase q
    have s := h.jetSetup.slotLaws hl.full
    have hb' : (Port.slot b).Broad w f := hb
    refine ⟨s.toPacketLaws.rational hb'.fits.valid hf, ?_⟩
    exact s.res_range (h.firm hf) (Port.broad_tape.mpr hw) (Port.le_tape _) hb'

theorem simultaneousScope [HaveSimultaneous] [TapeMap.PhaseAPI] [LevelSourceAPI]
    [LevelPostAPI] [HaveSC] : SimultaneousScope where
  toSlotTheoremAxes := slotTheoremAxes
  simultaneous T _ _ t ht hf hu := by
    obtain ⟨C, hn, hr, l, hl⟩ := HaveSimultaneous.amplify T t ht hf hu
    refine ⟨C, hn, hr, ?_, ?_, l, hl⟩
    · change C.rank * t.mult = _
      rw [hr, one_mul]
    · intros _ _ _ _ _ _ _ _ _ _ _
      exact TapeMap.PhaseAPI.phase_amplify hn (by rw [hr]; exact zero_lt_one)
  pullback h _ hl _ hw _ _ hx := hl.sections_post h hw hx
  pullback_simultaneous hl _ _ hw _ _ hx := hl.isTape.sections_proj hw hx

end OAI.NumberTheory.Langlands.FundamentalCurve
