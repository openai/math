module

public import OAI.NumberTheory.ShaFiniteness.Tape.Sample

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR
variable {D : Script} {S : Square D}

namespace Square
variable (S) (q : Nat.Primes)

/-- Test membership via a single rational prime and all depths. -/
def testLow (U : S.Sections) : S.Sections :=
  fun w => ⨅ d, (S.low q d w).comap (S.sample q d U)

theorem le_testLow_iff (T U : S.Sections) :
    T ≤ S.testLow q U ↔ ∀ d, S.sample q d T ≤ S.sample q d U := by
  change (∀ w, T w ≤ _) ↔ _
  simp only [testLow,le_iInf_iff,sample,iSup_le_iff]
  rw [forall_comm]
  exact forall_congr' fun _ => forall_congr' fun _ => (Hom.gc ..).symm

theorem le_testLow (U) : U ≤ S.testLow q U := (S.le_testLow_iff ..).mpr fun _ => le_rfl

theorem testLow_le (U w) : S.testLow q U w ≤ S.sample q w U := by
  refine (iInf_le (fun d => (S.low q d w).comap (S.sample q d U)) w).trans ?_
  rw [S.low_self]
  exact le_rfl

variable {S} {U : S.Sections}

theorem Neutral.testLow (h : S.Neutral U) : S.Neutral (S.testLow q U) :=
  fun w => (S.neutral w).iInf fun d =>
    (S.neutral w).comap (S.neutral d) (S.low_integral q d w) (h.sample q d)

theorem Module.testLow (h : S.Module U) : S.Module (S.testLow q U) := by
  intro f hf hsc v w hw
  refine le_iInf fun d => ?_
  rw [Hom.gc, ← Hom.comp_comap,S.low_send q d hf hw,Hom.comp_comap]
  refine (iInf_le _ d).trans ?_
  exact Hom.comap_mono _ ((Hom.gc ..).mp (h.stable_sample q d hf hsc))

end Square

namespace Tape

variable (t : Tape S) [t.Register] (q : Nat.Primes)
variable {T : S.Sections}

theorem generic_testLow (h : S.Module T) : t.generic (S.testLow q T) = t.generic T :=
  (rank_eq (t.generic_mono (S.le_testLow q T)) (t.len_generic_le (h.testLow q) fun _ hw =>
    (len_mono (S.testLow_le ..)).trans (t.len_sample_le q hw h))).symm

/-- Saturation is completely determined by its low digit images. -/
theorem testLow_sat (X) : S.testLow q (t.sat X) = t.sat X := by
  refine le_antisymm (t.le_sat_of_neutral ((t.sat_module X).testLow q)
    ((t.neutral_sat X).testLow q) ?_) (S.le_testLow q _)
  rw [t.generic_testLow q (t.sat_module X)]
  exact t.generic_sat_le' _

theorem le_sat_iff_generic (h : S.Module T) (X) :
    T ≤ t.sat X ↔ t.generic T ≤ t.generic (t.sat X) := by
  refine ⟨fun H => t.generic_mono H, fun H => ?_⟩
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  rw [← t.testLow_sat q X, S.le_testLow_iff]
  intro d
  rcases le_total d 0 with hd|hd
  · rw [S.bot_V hd (S.sample q d T)]
    exact bot_le
  refine (S.sample_mono q d (show T ≤ T ⊔ t.sat X from le_sup_left)).trans
    (rank_eq (S.sample_mono q d le_sup_right)
      ((t.len_sample_le q hd (h.sup (t.sat_module X))).trans ?_)).ge
  rw [t.generic_sup', sup_eq_right.mpr H,t.len_sample_sat q hd]

namespace Proof

/-- Saturation results follow from the register laws. -/
scoped instance saturation : t.Saturation where
  generic_inf := t.generic_inf'
  generic_sup := t.generic_sup'
  len_le_generic := t.len_le_generic'
  tendsto_generic h := (t.slope_generic h).tendsto
  module_sat := t.sat_module
  deg_sat := t.neutral_sat
  sat_inf := t.sat_inf'
  generic_sat_le := t.generic_sat_le'
  generic_sat := t.generic_sat'
  le_sat := t.le_sat_of_neutral
  le_sat_of_small h hX k := (t.le_sat_iff_generic h _).mpr (k.trans_eq (t.generic_sat' hX).symm)
  sat_act := t.sat_act'
  comap_sat_scalar := t.comap_sat_scalar'
  stable_scalar := t.stable_scalar'
  generic_map_le hf _ _ h _ hc := t.generic_map_le' hf h hc

end Proof
end Tape
end OAI.NumberTheory.ShaFiniteness
