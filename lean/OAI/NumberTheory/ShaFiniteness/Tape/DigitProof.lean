module

public import OAI.NumberTheory.ShaFiniteness.Tape.SpotRank
public import OAI.NumberTheory.ShaFiniteness.Tape.DigitRebate

/-!
# Conclusion of digit theory
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Tape.Proof

variable {D : Script} {S : Square D} (t : Tape S) [t.Register] [t.Low]

scoped instance digits : t.Digits where
  digit_self q d := by rw [Low.digit]; exact S.low_self q d
  digit_ker q _ hd w := by rw [Low.digit,S.low_ker q hd]
  digit_prefix q d _ _ h := by rw [Low.digit,S.low_prefix q d h]
  digit_integral q d w := by rw [Low.digit]; exact S.low_integral q d w
  digAct_integral q d _ h := by rw [Low.digAct]; exact S.lowAct_integral q d h
  digit_act q d _ h _ _ hw := by rw [Low.digit,Low.digAct,S.low_send q d h hw]
  read_sat q d _ h := by rw [Low.digit]; exact t.read_eq_sample q d h
  len_read q d hd _ h := by rw [t.len_read_any q d h,max_eq_left hd]
  deg_read q d _ h := t.neutral_read' q d h
  read_mono q d _ _ h := t.read_mono' q d h
  read_map q d _ hf _ _ h k l := by rw [Low.digAct]; exact t.lowAct_read q d hf h k l
  len_digAct_map_read_crt hX _ v _ hd _ hf _ h he := by
    rw [Low.digAct,S.lowAct_eq_spot (VPlace.mk v) hf (h.congr (by simp))
      (fun _ hv => he _ (by simpa)), t.len_spot_read _ hd hX.adm]
  read_cheap q d _ h := t.read_cheap' q d h
  read_rebate s _ hf _ _ h k d := by rw [Low.digAct]; exact t.rebate s hf h k d

end OAI.NumberTheory.ShaFiniteness.Tape.Proof
