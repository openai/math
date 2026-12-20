module

public import OAI.NumberTheory.ShaFiniteness.Tape.Cuts
public import OAI.NumberTheory.ShaFiniteness.Tape.Module

/-!
# Sections, saturation, and scalar reflection
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Stage.Obj
variable {D : Script}

theorem Script.pow_ne_zero (D : Script) (q d) : D.pow q d ≠ 0 := by
  intro h
  have e := D.pow_add q d (-d)
  rw [add_neg_cancel,D.pow_zero,h,zero_mul] at e
  exact one_ne_zero e

theorem Square.ev_long (S : Square D) (n : ℕ) :
    Function.Bijective (S.ev (S.long n) (n+1)) := by
  rw [← S.long_width]
  exact S.ev_bijective _

namespace Tape

variable {S : Square D} (t : Tape S)
variable {X Y : t.Cut} {B : t.Hist}
variable {w w' : ℝ} {f : D.R}

section Register
variable [t.Register]

theorem take_mono : Monotone t.take :=
  fun _ _ h => inf_eq_left.mp (by rw [← t.take_inf,inf_eq_left.mpr h])

theorem generic_mono : Monotone t.generic :=
  fun _ _ h => t.take_mono (fun _ => Hom.map_mono _ (h _))

@[simp] theorem generic_bot : t.generic ⊥ = ⊥ := by
  rw [generic, show S.evalLong ⊥ = ⊥ from funext fun _ => Hom.map_bot _, t.take_bot]

@[simp] theorem generic_top : t.generic ⊤ = ⊤ := by
  have H : S.evalLong ⊤ = ⊤ := funext fun n => Hom.range_eq_top.mpr (S.ev_long n).2
  rw [generic,H,t.take_top]

end Register

section Saturation
variable [t.Saturation]

theorem len_sat_le (X) (hw : 0 ≤ w) : len (t.sat X w) ≤ w * len X :=
  (t.len_le_generic (t.module_sat X) hw).trans (mul_le_mul_of_nonneg_left
    (len_mono (t.generic_sat_le X)) hw)

theorem len_sat_cheap (h : t.Cheap X) (hw : 0 ≤ w) : len (t.sat X w) = w * len X :=
  (t.len_sat_le _ hw).antisymm (sub_nonpos.mp ((h.small.defect_le w).trans_eq h.ht))

@[simp] theorem sat_bot : t.sat ⊥ = ⊥ := by
  funext w
  change t.sat ⊥ w = ⊥
  rcases le_total 0 w with hw|hw
  · exact len_eq_zero.mp (le_antisymm (by simpa using t.len_sat_le ⊥ hw) (Cut.len_nonneg _))
  · exact S.bot_V hw _

theorem map_sat_le (hf : f.Good D.n) (hw : w + f.cost D.n ≤ w') (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sat X w) ≤ t.sat Y w' := by
  rw [(S.send f w w').gc,← t.sat_act hf hw]
  exact t.sat_mono (((t.act f).gc ..).mp h) w

theorem comap_sat_pow (q) {d} (hd : 0 ≤ d) (hw : w + d ≤ w') (X) :
    (S.send (D.pow q d) w w').comap (t.sat X w') = t.sat X w :=
  t.comap_sat_scalar (D.good_pow q hd) (D.scalar_pow ..) (D.pow_ne_zero q d) (D.wc_pow q hd hw) X

theorem prefixClosed_sat (X) : S.PrefixClosed (t.sat X) :=
  fun _ _ hw => t.comap_sat_scalar Op.good_one Op.scalar_one' one_ne_zero (D.wc_one hw) X

variable [t.Register]

theorem le_sat_iff {T} (h : S.Module T) (hn : S.Neutral T) (X) :
    T ≤ t.sat X ↔ t.generic T ≤ X :=
  ⟨fun k => (t.generic_mono k).trans (t.generic_sat_le X),t.le_sat h hn⟩

theorem sat_iInf {ι : Sort*} (X : ι → t.Cut) :
    t.sat (⨅ i, X i) = ⨅ i, t.sat (X i) := by
  refine le_antisymm (le_iInf fun i => t.sat_mono (iInf_le _ _)) ?_
  exact t.le_sat (.iInf fun i => t.module_sat (X i))
    (show S.Neutral _ from .iInf fun i => t.neutral_sat _)
    (le_iInf fun i => (t.generic_mono (iInf_le _ i)).trans (t.generic_sat_le _))

theorem le_sat_iff_of_small {T} (h : S.Module T) (k : t.Small X) :
    T ≤ t.sat X ↔ t.generic T ≤ X :=
  ⟨fun hl => (t.generic_mono hl).trans (t.generic_sat_le X), t.le_sat_of_small h k⟩

theorem span_le_iff {T s} (hn : (S.V s).Neutral (T s)) (X) :
    t.span T s ≤ X ↔ T s ≤ t.sat X s :=
  (t.le_sat_iff (S.module_gen T s) (S.neutral_gen hn) X).symm.trans
    ((t.module_sat X).gen_le_iff T s)

theorem span_le_iff_of_small (T s) (h : t.Small X) :
    t.span T s ≤ X ↔ T s ≤ t.sat X s :=
  (t.le_sat_iff_of_small (S.module_gen T s) h).symm.trans
    ((t.module_sat X).gen_le_iff T s)

theorem sat_motion (g X w) :
    t.sat (t.motion g X) w = S.sendMotion w g (t.sat X w) := by
  rw [S.sendMotion_apply]
  apply Hom.map_comap_of_surjective (S.send_gate_bijective w g).2 _ |>.symm.trans
  rw [← t.sat_act (Op.good_gate g) (D.wc_gate g le_rfl), t.motion_apply,
    Hom.comap_map_of_injective (t.act_gate_bijective g).1]

end Saturation

theorem neutral_sol [t.Solutions] (B) : S.Neutral (t.sol B) := t.deg_sol B

theorem neutral_sec [t.Solutions] (B X) : S.Neutral (t.sec B X) :=
  (t.neutral_sol B).inf (t.neutral_sat X)

theorem module_sec [t.Solutions] (B X) : S.Module (t.sec B X) :=
  (t.module_sol B).inf (t.sat_module X)

@[simp] theorem sec_nil [t.Solutions] (X) : t.sec [] X = t.sat X := by
  funext w
  rw [sec,t.sol_nil]
  exact top_inf_eq _

variable [t.Saturation]

@[simp] theorem sec_bot (B) : t.sec B ⊥ = ⊥ :=
  bot_unique ((t.sec_le_sat B ⊥).trans t.sat_bot.le)

theorem sec_inf (B X Y) : t.sec B (X ⊓ Y) = t.sec B X ⊓ t.sec B Y := by
  funext w
  rw [Pi.inf_apply,sec,t.sat_inf,Pi.inf_apply,sec,sec,inf_inf_inf_comm,inf_idem]

variable [t.Solutions]

theorem prefixClosed_sec (B X) : S.PrefixClosed (t.sec B X) :=
  (t.prefixClosed_sol B).inf (t.prefixClosed_sat X)

theorem sec_kernel (hf : f.Good D.n) (hB : B.On (t.Stable f))
    (hw : w + f.cost D.n ≤ w') (X Y) :
    t.sec B (X ⊓ (t.act f).comap Y) w =
      t.sec B X w ⊓ (S.send f w w').comap (t.sec B Y w') := by
  have h := ((S.send f w w').gc ..).mp (t.sol_act hf hB hw)
  rw [sec,sec,sec,t.sat_inf,Pi.inf_apply,t.sat_act hf hw,Hom.comap_inf,
    inf_inf_inf_comm,inf_eq_left.mpr h]

theorem map_sec_le (hf : f.Good D.n) (hB : B.On (t.Stable f))
    (hw : w + f.cost D.n ≤ w') (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sec B X w) ≤ t.sec B Y w' :=
  le_inf (((S.send f w w').map_mono (t.sec_le_sol _ _ _)).trans (t.sol_act hf hB hw))
    (((S.send f w w').map_mono (t.sec_le_sat _ _ _)).trans (t.map_sat_le hf hw h))

theorem comap_sec_block {q} (hq : B.At (fun v => v.1 ≠ q)) {d}
    (hd : 0 ≤ d) (hw : w + d ≤ w') (X) :
    (S.send (D.pow q d) w w').comap (t.sec B X w') = t.sec B X w := by
  rw [sec,sec,Hom.comap_inf,t.comap_sol_block hq hd hw,t.comap_sat_pow q hd hw]

variable [t.Register]

omit [t.Saturation] in
theorem sol_motion (g B w) :
    t.sol (B.instCut (t.motion g)) w = S.sendMotion w g (t.sol B w) :=
  t.sol_gate g B w

theorem sec_motion (g B X w) :
    t.sec (B.instCut (t.motion g)) (t.motion g X) w = S.sendMotion w g (t.sec B X w) := by
  rw [sec,t.sol_motion,t.sat_motion]
  exact ((S.sendMotion w g).toOrderIso.map_inf ..).symm

end Tape
end OAI.NumberTheory.ShaFiniteness
