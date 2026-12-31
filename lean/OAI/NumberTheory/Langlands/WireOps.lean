module

public import OAI.NumberTheory.Langlands.EN.Em.Direct
public import OAI.NumberTheory.Langlands.WireLens
public import OAI.NumberTheory.Langlands.AbelShear
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Operations on wires

Computing pushes and pulls along dual morphisms: they are `Em.pull` and
`Em.direct` in the emitter lattice. For group flags these give the two grades
and padding, realizing the reversed short exact sequence
(P7 wave-entropy EN3–4). All this works on any lens; for example the same
computations apply equally on generic indicators and local windows.

We also give the formula for graph subobjects as gates (cf. EN5–6), even
for maps with small errors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Lens

open EN ALab
open scoped Ac

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G]
variable {P : Plan K} {hr : RatesOK G P.N}
variable {D : Ac.{0}} [Abel D] [Measured D] {F : AF P.rows D} {a b : ℝ}
variable (l : (emScene G P hr).Lens F a b)
variable {A B : ALab K} (w : P.Wire A) (v : P.Wire B)

theorem readWire_push_fst (u : Sb (F (bip w.row v.row))) :
    l.readWire w ((F.map bip.fst).push u) =
      (l.readWire (w.prod v) u).ker (.right A B) := by
  rw [readWire, l.read_fst, emScene.fst, readWire]
  apply eq_of_forall_ge_iff
  intro x
  rw [Em.act_le, Em.ker_le, Em.ker_le, Em.emit_act_iff, Em.state_act, emit_push_iff]
  have : (w.prod v).approxGate.symm.fwd.toMap.comp (Flag.right A B).i.toMap =
      (Flag.right _ _).i.toMap.comp w.approxGate.gate.symm.toMap :=
    Lab.Map.ext fun _ => Prod.ext rfl (map_zero v.equiv.symm)
  rw [this]
  rfl

theorem readWire_pull_inr (u : Sb (F (bip w.row v.row))) :
    l.readWire v ((F.map bip.inr).pull u) =
      (l.readWire (w.prod v) u).quot (.right A B) := by
  rw [readWire, l.read_ker, emScene.ker, readWire]
  apply eq_of_forall_le_iff
  intro x
  rw [Em.le_act, Em.le_quot, Em.le_quot, Em.emit_act_iff, Em.state_act, emit_push_iff]
  rfl

/-- Push on subobjects reads as predicate pullback. In particular,
`Em.emit_pull_iff` tests emission into it on any value. -/
theorem readWire_push (f : Approx P.N A B) (u : Sb (F v.row)) :
    l.readWire w ((F.map (w.dual v f)).push u) = (l.readWire v u).pull hr f a := by
  -- The candidate is in the image: pair, gate, grade.
  obtain ⟨t, ht⟩ : (l.readWire v u).pull hr f a ∈ Set.range (l.readWire w) := by
    rw [Em.pull, ← l.readWire_bot w, ← l.readWire_prodSb,
      ← l.readWire_push_gate (w.prod v), ← l.readWire_push_fst]
    exact Set.mem_range_self _
  rw [← ht]
  congr 1
  apply eq_of_forall_ge_iff
  intro z
  rw [l.test_dual, ← l.readWire_le_readWire w, ht, Em.pull_le, and_iff_right (l.c_le_readWire ..)]

/-- Pull on subobjects reads as predicate direct image. -/
theorem readWire_pull (f : Approx P.N A B) (u : Sb (F w.row)) :
    l.readWire v ((F.map (w.dual v f)).pull u) = (l.readWire w u).direct hr f b := by
  obtain ⟨t, ht⟩ : (l.readWire w u).direct hr f b ∈ Set.range (l.readWire v) := by
    rw [Em.direct, ← l.readWire_top v, ← l.readWire_prodSb,
      ← l.readWire_pull_gate (w.prod v) (w.prod v), ← l.readWire_pull_inr]
    exact Set.mem_range_self _
  rw [← ht]
  congr 1
  apply eq_of_forall_le_iff
  intro z
  rw [← Mor.push_le_iff, l.test_dual, ← l.readWire_le_readWire v, ht, Em.le_direct,
    and_iff_right (l.readWire_le_c ..)]

theorem readWire_push_exact (f : A.Hom B) (u : Sb (F v.row)) :
    l.readWire w ((F.map (w.exact v f)).push u) = (l.readWire v u).inverse f a :=
  l.readWire_push w v (.exact _ f) u

theorem readWire_pull_exact (f : A.Hom B) (u : Sb (F w.row)) :
    l.readWire v ((F.map (w.exact v f)).pull u) = (l.readWire w u).forward f b :=
  l.readWire_pull w v (.exact _ f) u

/-! ## Flag grading -/

variable {L Q : ALab K} (m : P.Wire L) (q : P.Wire Q) (p : Flag A L Q)

theorem readWire_ker (u : Sb (F m.row)) :
    l.readWire w ((F.map (w.exact m p.i)).push u) = (l.readWire m u).ker p := by
  rw [l.readWire_push_exact, Em.inverse_i, sup_eq_right]
  exact (Em.ker_c ..).symm.le.trans (Em.ker_mono p (l.c_le_readWire m u))

theorem readWire_quot (u : Sb (F m.row)) :
    l.readWire q ((F.map (m.exact q p.p)).pull u) = (l.readWire m u).quot p := by
  rw [l.readWire_pull_exact, Em.forward_p, inf_eq_right]
  exact (Em.quot_mono p (l.readWire_le_c m u)).trans (Em.quot_c ..).le

include l in
theorem wire_monic : (F.map (m.exact q p.p)).Monic := by
  rw [Mor.monic_iff_ker, ← Mor.pull_bot]
  apply l.readWire_injective q
  rw [l.readWire_quot, l.readWire_bot, l.readWire_bot, Em.quot_c]

include l in
theorem wire_epic : (F.map (w.exact m p.i)).Epic := by
  rw [Mor.epic_iff_range, ← Mor.push_top]
  apply l.readWire_injective w
  rw [l.readWire_ker, l.readWire_top, l.readWire_top, Em.ker_c]

include l in
/-- Realization takes any flag to a reversed short exact sequence. -/
theorem shortExact_wire :
    ShortExactA (F.map (m.exact q p.p)) (F.map (w.exact m p.i)) := by
  have hp := l.wire_monic m q p
  have hi := l.wire_epic w m p
  refine ⟨hp, (len_faithful D).exact_of_rk_add ?_ ?_, hi⟩
  · rw [← F.map_seq, ← Plan.Wire.exact_comp,
      show p.p.comp p.i = 0 from Hom.ext p.p_i, Plan.Wire.exact_zero, AF.map_zero]
  · rw [(len D).rk_monic hp, (len D).rk_epic hi, l.len_wire w, l.len_wire m, l.len_wire q,
      rate_gate G p.coord, rate_prod, mul_add]

end OAI.NumberTheory.Langlands.Arrows.Scene.Lens

/-! ## Graph as gate -/

namespace OAI.NumberTheory.Langlands.EN

open ALab

variable {K : LabelKit} {N : Nulls K} {A B : ALab K}

/-- Positive shear with target block first:
`(y,x) ↦ (y + f x, x)`. -/
def upperShear (f : Approx N A B) : ApproxGate N (B.prod A) (B.prod A) :=
  let p := Approx.exact N (.fst B A)
  let q := Approx.exact N (.snd B A)
  ⟨(.trans (.swap ..) (.trans (shear B f.toMap) (.swap ..))), ((p + f.comp q).pair q).err⟩

theorem upperShear_apply (f : Approx N A B) (x : B.prod A) :
    (upperShear f).gate x = (x.1 + f x.2, x.2) := rfl

theorem upperShear_symm_apply (f : Approx N A B) (x : B.prod A) :
    (upperShear f).gate.symm x = (x.1 + -f x.2, x.2) := rfl

theorem dual_upperShear {P : Plan K} (w : P.Wire A) (v : P.Wire B) (f : Approx P.N A B) :
    (v.prod w).dual (v.prod w) (upperShear f).fwd = (bip.shear (w.dual v f)).hom := by
  let p := Approx.exact P.N (.fst B A)
  let q := Approx.exact P.N (.snd B A)
  have hp : (v.prod w).dual v p = bip.inl := v.exact_fst w
  have hq : (v.prod w).dual w q = bip.inr := v.exact_snd w
  rw [show (upperShear f).fwd = (p + f.comp q).pair q from rfl, Plan.Wire.dual_pair,
    map_add, Plan.Wire.dual_comp _ w, hp, hq]
  apply bip.ext_out <;> simp

end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.AF

open bip

theorem graphSb_map_eq_shear {C D : Ac} [Abel D] (F : AF C D) {X Y} (f : Mor X Y) :
    F.graphSb (F.map f) = (F.map (shear f).hom).push (F.prodSb ⊤ ⊥) := by
  change _ = (F.iso (shear f)).hom.push _
  rw [IsoA.push_eq_pull]
  ext z
  change _ ↔ z ∈ (F.map (lift fst (snd + Mor.seq fst (-f)))).pull _
  simp only [mem_graphSb, Mor.mem_pull, mem_prodSb, Sb.mem_top, true_and, Sb.mem_bot,
    map_lift_apply, snd_pair, F.map_add, F.map_seq, F.map_neg, Mor.add_apply,
    Mor.seq_apply, Mor.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  exact eq_comm

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Lens

open EN ALab
open scoped Ac

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G]
variable {P : Plan K} {hr : RatesOK G P.N}
variable {D : Ac.{0}} [Abel D] [Measured D] {F : AF P.rows D} {a b : ℝ}
variable (l : (emScene G P hr).Lens F a b)
variable {A B : ALab K} (w : P.Wire A) (v : P.Wire B)

theorem readWire_shear (f : Approx P.N A B) (u : Sb (F (bip v.row w.row))) :
    l.readWire (v.prod w) ((F.map (bip.shear (w.dual v f)).hom).push u) =
      (l.readWire (v.prod w) u).act hr (upperShear f).symm := by
  rw [← dual_upperShear]
  exact l.readWire_push_gate (v.prod w) (v.prod w) (upperShear f) u

theorem readWire_graphSb (f : Approx P.N A B) :
    l.readWire (v.prod w) (F.graphSb (F.map (w.dual v f))) =
      ((Em.c G B b).pair (Em.c G A a)).act hr (upperShear f).symm := by
  rw [AF.graphSb_map_eq_shear, readWire_shear, readWire_prodSb, readWire_top, readWire_bot]

end OAI.NumberTheory.Langlands.Arrows.Scene.Lens
