module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Port
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Relay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rope.RopeForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# Port cables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


section

variable {R : Arith}

theorem upper_iff (B : R.Bundle) (t ε : ℝ) :
    B.tiltSup [] t ≤ ε ↔ ∀ p, B.d p ≤ ↑(t * rk p + ε) := by
  simp only [Bundle.tiltSup, List.map_nil, List.sum_nil, EReal.coe_zero, add_zero,
    iSup_le_iff]
  refine forall_congr' fun p => ?_
  rw [EReal.sub_le_iff_le_add, ← EReal.coe_add, add_comm ε]
  · rfl
  all_goals simp

theorem lower_iff (B : R.Bundle) (t ε : ℝ) :
    B.tiltSup [] (-t) ≤ ↑(B.deg + t * B.rank + ε) ↔
      ∀ p, B.d p ≤ B.d ⊤ + ↑(t * (B.rank - rk p) + ε) := by
  rw [upper_iff, B.d_top]
  refine forall_congr' fun p => ?_
  rw [← EReal.coe_add, show -t * rk p + (B.deg + t * B.rank + ε) =
    B.deg + (t * (B.rank - rk p) + ε) by ring]

theorem defect_eq {X Y : R.G} (r : RelA X Y) :
    r.defect (len _) = R.rank X - rk r.dom + (R.rank Y - rk r.range) +
      (rk r.ker + rk r.mulVal) := by
  rw [RelA.defect_eq]
  nth_rw 1 [RelA.rank_eq_dom]
  change R.rank X - (rk r.dom - rk r.ker) + (R.rank Y - (rk r.range - rk r.mulVal)) = _; ring


namespace Cable

variable {X : R.G} {a b c : Cable X} {i : IsoA a.B.gen b.B.gen}

theorem Link.atIso (h : a.Link b i) {j} (e : i.hom = j.hom) : a.Link b j :=
  Fits.atIso h rfl e

theorem Link.charge' (h : a.Link b i) (v : Place R) {r s} (e : r = s) :
    (a.charge v r).Link (b.charge v s) i := by
  subst e; exact h.charge v _

theorem charge_plus' {Y : R.G} (a : Cable X) (b : Cable Y) (v : Place R)
    {r s} (e : r = s) :
    ((a.plus b).charge v r).Link ((a.charge v r).plus (b.charge v s)) (.refl _) := by
  subst e; exact a.charge_plus v b _

end Cable
end

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Port

abbrev air (D : R.wires.SubRightAct (TimeGroup G)) : BasedTMap (res D).F R.nInclT :=
  (res D).realize.toBasedTMap

variable (a : Port D X) (v : Place R)

@[instance_reducible]
def station (i : I) : Relay.Station (res D).F (X.rep i) := ⟨a.y i, a.tag i⟩

@[instance_reducible]
def rope : Rope (amber U R X) :=
  ⟨fun i => (Relay.send (air D) (a.station i)).charge v (a.c i)⟩

theorem rope_score (i : I) (p) : ((a.rope v).B i).d p = a.score i p := by
  change ((a.paint i).shift v _).d p = _
  rw [Bundle.d_shift, mul_div_cancel₀ _ v.weight_pos.ne', mul_comm]
  rfl

theorem rope_d : (a.rope v).d = a.d := by
  funext K
  unfold Rope.d Rope.value
  simp_rw [a.rope_score]
  rfl

variable {a}

theorem Valid.calm (h : a.Valid) : (a.rope v).Calm := by
  have t : (a.rope v).Stable := by
    unfold Rope.Stable
    simp_rw [defect_eq]
    exact h.graph
  refine ⟨t, t.bd, fun ε e => ?_, fun ε e => ?_⟩
  · simp_rw [upper_iff, rope_score]; exact h.upper ε e
  · simp_rw [lower_iff, rope_score]; exact h.lower ε e

theorem valid_of_calm (h : (a.rope v).Calm) : a.Valid := by
  refine ⟨?_, fun ε e => ?_, fun ε e => ?_⟩
  · have t := h.stable
    unfold Rope.Stable at t
    simp_rw [defect_eq] at t; exact t
  · have t := h.ui.upper ε e
    simp_rw [upper_iff, rope_score] at t; exact t
  · have t := h.ui.lower ε e
    simp_rw [lower_iff, rope_score] at t; exact t

@[instance_reducible]
def lawn (X : Clear U R) : Rope (amber U R X) :=
  ⟨fun i => Relay.idle R.nInclT (X.rep i)⟩

theorem rope_idle (X : Clear U R) (i : I) :
    (((idle D X).rope v).cable i).Link ((lawn X).cable i) ((air D).giso _) :=
  ((Cable.charge_zero v _).trans (Relay.send_idle (air D) (X.rep i))).atIso (Mor.aid_seq _)

theorem rope_link (b : Port D X) (e : a.c = b.c) (i : I) {j}
    (h : (a.station i).Link (b.station i) j) :
    ((a.rope v).cable i).Link ((b.rope v).cable i) ((air D).g.iso j) :=
  (Relay.link_send (air D) h).charge' v (congrFun e i)

variable (a) (b : Port D Y)

theorem rope_plus (e : a.c = b.c) (i : I) :
    (((a.plus b).rope v).cable i).Link (((a.rope v).plus (b.rope v)).cable i)
      ((air D).g.bipIso ..) := by
  have h := Relay.send_plus (air D) (a.station i) (b.station i)
  have j := h.trans (Relay.outside_plus .. |>.symm)
  exact ((j.charge v (a.c i)).trans (Cable.charge_plus' _ _ v (congrFun e i))).atIso
    ((Mor.seq_aid _).trans (Mor.seq_aid _))

theorem rope_tensor (i : I) :
    (((a.tensor b).rope v).cable i).Link (((a.rope v).tensor (b.rope v)).cable i)
      ((air D).tg.mul ..).symm := by
  have h := Relay.send_tensor (air D) (a.station i) (b.station i)
  have j := h.symm.trans (Relay.outside_tensor .. |>.symm)
  exact ((j.charge v _).trans (Cable.charge_tensor v _ _ (a.c i) (b.c i))).atIso
    ((Mor.seq_aid _).trans (Mor.seq_aid _))

section

variable (X Y)

theorem lawn_unit : lawn (tUnit (Clear U R)) = Rope.unit U R := rfl

theorem lawn_tensor : (lawn X).tensor (lawn Y) = lawn (X ⊗ₒ Y) :=
  congrArg Rope.mk (funext fun _ => congrArg (Cable.mk _) (RelA.twist_refl ..))

theorem lawn_plus : (lawn X).plus (lawn Y) = lawn (bip X Y) := by
  have r (P Q : R.G) : (RelA.refl P).prod (RelA.refl Q) = RelA.refl _ := by
    simpa using (RelA.run_asRel_prod (aid P) (aid Q))
  exact congrArg Rope.mk (funext fun _ => congrArg (Cable.mk _) (r ..))

theorem lawn_cut (p : (lawn X).Cuts) :
    (lawn X).cut p = (rawPlan U R).sub (amber U R X) p :=
  congrArg _ (funext fun _ => RelA.refl_pull _)

theorem lawn_calm : (lawn X).Calm := by
  have h : (lawn X).Stable :=
    tendsto_const_nhds.congr fun _ => (RelA.defect_refl _).symm
  have n (i) : ((lawn X).B i).Neutral := R.neutral_ofN _
  refine ⟨h, h.bd, fun ε e => ⟨0, Eventually.of_forall fun i => ?_⟩,
    fun ε e => ⟨0, Eventually.of_forall fun i => ?_⟩⟩
  · rw [upper_iff]; exact fun p => ((n i).nonpos p).trans (by simp [e.le])
  · rw [lower_iff, Bundle.d_top, (n i).deg]
    exact fun p => ((n i).nonpos p).trans (by simp [e.le])

theorem lawn_nonpos (K) : (lawn X).d K ≤ 0 :=
  iSup₂_le fun p _ => le_of_tendsto' ((lawn X).tendsto_value p)
    (fun _ => (R.neutral_ofN _).nonpos _)

theorem lawn_clear (K) (h : ClearCut (X := X) K) : (lawn X).d K = 0 := by
  refine le_antisymm (lawn_nonpos X K) ?_
  obtain ⟨s, rfl⟩ := (clearCut_iff _).mp h
  rw [← lawn_cut]
  refine le_trans ?_ ((lawn X).value_le _)
  exact ge_of_tendsto' ((lawn X).tendsto_value _) (fun i => (R.clear_sub_nGen (s i)).ge)

end

end Port

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
