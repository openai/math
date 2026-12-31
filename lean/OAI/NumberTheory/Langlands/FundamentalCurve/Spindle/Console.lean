module
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Station
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.Sq.SqBasic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A regular window and landing-site data; port forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}


structure Console (U : UFrame I) (D : R.wires.SubRightAct (TimeGroup G)) where
  w : Window D
  good : (res D).Good false
  tr : D.TranslateLaw false
  v : Place R
  T : Arith
  L : Arith
  s : Map T L
  l : ALim U (fun _ => R) s

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

omit [Serre.Available] in
include c in
theorem coherent : R.Coherent := c.w.reg.coherent

open Classical in
def form (a : Port D X) : Form (c.l.under (amber U R X)) :=
  if h : a.Valid then (h.calm c.v).form c.l else (lawn_calm X).form c.l

theorem form_eq (h : a.Valid) : c.form a = (h.calm c.v).form c.l := dite_eq_left h

theorem degree (h : a.Valid) (K) : (c.form a).d (c.l.under.sub K) = a.d K := by
  rw [c.form_eq h, Rope.Calm.degree, rope_d]

omit [Serre.Available] in
private theorem induce {C E : Ac} [Abel C] [Abel E] [Measured C] [Measured E]
    {F : AF C E} (h : F.Scales 1) (X : C) (H : Degree (Sb (F X))) :
    ∃ K : Degree (Sb X), ∀ p, K p = H (F.sub p) := by
  have w : Isometry (F.sub (X := X)) := Isometry.of_dist_eq fun p q => by
    rw [Sb.dist_eq, Sb.dist_eq, h.sbDist_eq]
  exact ⟨{
    toFun := fun p => H (F.sub p)
    bot := by rw [AF.sub_bot, H.bot]
    top_ne_bot := by rw [AF.sub_top]; exact H.top_ne_bot
    bounded := H.bounded.imp fun _ t _ => t _
    supermod := fun p q => by
      dsimp only; rw [h.exact.sub_sup, h.exact.sub_inf]; exact H.supermod _ _
    usc := H.upperSemicontinuous.comp w.continuous
  }, fun _ => rfl⟩

include c in
theorem ok (h : a.Valid) : a.DegreeOK := by
  have := c.l.reg_wide.coherent
  obtain ⟨K, hK⟩ := induce c.l.under_scales _ (c.form a).rep.degree
  exact ⟨K, fun p => (hK p).trans (c.degree h p)⟩

theorem carries {z : Rope (amber U R X)} (hz : z.Calm) (k : (a.rope c.v).Agrees z) :
    a.Valid ∧ c.form a = hz.form c.l := by
  have := c.coherent
  have h := hz.transfer k.symm
  have ha := valid_of_calm _ h
  exact ⟨ha, (c.form_eq ha).trans (h.form_transfer c.l hz k)⟩

variable (X) in
theorem idle_rule :
    (Port.idle D X).Valid ∧ c.form (Port.idle D X) = (lawn_calm X).form c.l :=
  c.carries _ (fun i => (rope_idle c.v X i).agrees)

include c in
theorem idle (X : Clear U R) : (Port.idle D X).Valid := (c.idle_rule X).1

theorem unit :
    c.form (Port.idle D (tUnit _)) = c.L.unit.form.reframe c.l.under.unit :=
  (c.idle_rule _).2.trans (Rope.Calm.form_unit _ (lawn_calm (tUnit (Clear U R))))

theorem plus_rule (h : a.Valid) (k : b.Valid) (e : a.c = b.c) :
    (a.plus b).Valid ∧ c.form (a.plus b) =
      ((c.form a).bip (c.form b)).reframe (c.l.under.bipIso ..).symm := by
  rw [c.form_eq h, c.form_eq k, ← Rope.Calm.form_plus]
  exact c.carries _ (fun i => (a.rope_plus c.v b e i).agrees)

include c in
theorem plus (h : a.Valid) (k : b.Valid) (e : a.c = b.c) : (a.plus b).Valid :=
  (c.plus_rule h k e).1

theorem tensor_rule (h : a.Valid) (k : b.Valid) :
    (a.tensor b).Valid ∧ c.form (a.tensor b) =
      ((c.form a).tensor (c.form b)).reframe (c.l.under.mul ..) := by
  rw [c.form_eq h, c.form_eq k, ← Rope.Calm.form_tensor]
  exact c.carries _ (fun i => (a.rope_tensor c.v b i).agrees)

include c in
theorem tensor (h : a.Valid) (k : b.Valid) : (a.tensor b).Valid :=
  (c.tensor_rule h k).1

theorem plus_degree (h : a.Valid) (k : b.Valid) (e : a.c = b.c) (p) :
    (a.plus b).d p = ((c.form a).bip (c.form b)).d
      ((c.l.under.bipIso ..).hom.push (c.l.under.sub p)) := by
  rw [← c.degree (c.plus h k e), (c.plus_rule h k e).2, Form.d_reframe,
    IsoA.pull_eq_push]; rfl

private theorem amber_diag (X : Clear U R) :
    (amber U R).sub (Sq.refl X).rel = (aid (amber U R X)).graph := by
  have t := (amber U R).sub_graph (aid X)
  rw [amber_bip, IsoA.refl_hom, Mor.aid_push, AF.map_aid] at t
  exact t

theorem alike {b : Port D X} (h : a.Valid) (k : b.Valid) (e : a.c = b.c)
    (f : c.form a = c.form b) : a.Alike b := by
  unfold Port.Alike Port.Sat
  dsimp only
  erw [amber_diag, Sq.refl_hi, Sq.refl_lo, AF.sub_top, AF.sub_bot, c.plus_degree h k e,
    AF.sub_graph, AF.map_aid, ← c.degree h, ← c.degree h, ← c.degree k, f]
  rw [Form.d_graph_eq.mpr (c.form b).integral_aid]
  simp

include c

theorem station_alike {b : Port D X} (h : a.Valid) (e : a.c = b.c)
    (k : ∀ i, (a.station i).Agrees (b.station i)) : a.Alike b := by
  have z : (a.rope c.v).Agrees (b.rope c.v) := by
    intro i
    obtain ⟨_, u⟩ := k i
    exact (rope_link c.v b e i u).agrees
  obtain ⟨hb, eq⟩ := c.carries (h.calm c.v) z.symm
  exact c.alike h hb e ((c.form_eq h).trans eq.symm)

theorem idle_d (X : Clear U R) (K) : (Port.idle D X).d K = (lawn X).d K := by
  rw [← c.degree (c.idle X), (c.idle_rule X).2, Rope.Calm.degree]

theorem idleLaw : IdleLaw U D where
  idle_zero X K h := (c.idle_d X K).trans (lawn_clear X K h)
  idle_le X K := (c.idle_d X K).trans_le (lawn_nonpos X K)
  idle_plus X Y := by
    apply c.alike (c.plus (c.idle X) (c.idle Y) rfl) (c.idle _) rfl
    rw [(c.plus_rule (c.idle X) (c.idle Y) rfl).2, (c.idle_rule X).2, (c.idle_rule Y).2,
      ← Rope.Calm.form_plus, (c.idle_rule _).2]
    exact Rope.Calm.form_transfer _ _ _ (by rw [lawn_plus]; exact fun _ => .refl _)
  idle_tensor X Y := by
    apply c.alike (c.tensor (c.idle X) (c.idle Y)) (c.idle _) (funext fun _ => add_zero 0)
    rw [(c.tensor_rule (c.idle X) (c.idle Y)).2, (c.idle_rule X).2, (c.idle_rule Y).2,
      ← Rope.Calm.form_tensor, (c.idle_rule _).2]
    exact Rope.Calm.form_transfer _ _ _ (by rw [lawn_tensor]; exact fun _ => .refl _)

theorem total (h : a.Valid) :
    Tendsto (fun i => a.score i ⊤) U.f (𝓝 (a.d ⊤)) := by
  have t := ((h.calm c.v).wins_top c.l).tendsto
  simp_rw [rope_score, rope_d] at t
  exact t

theorem recover (h : a.Valid) (K) :
    ∃ p : ∀ i, (a.paint i).Cut,
      (rawPlan U R).sub (amber U R X) (fun i => (a.label i).pull (p i)) = K ∧
      Tendsto (fun i => a.score i (p i)) U.f (𝓝 (a.d K)) := by
  obtain ⟨p, k⟩ := (h.calm c.v).wins c.l K
  have t := k.tendsto
  simp_rw [rope_score, rope_d] at t
  exact ⟨_, k.eq, t⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem zero (j : I → ℝ) : ((Port.idle D (0 : Clear U R)).reset j).Valid := by
  let a := Port.idle D (0 : Clear U R)
  have w (i : I) (p : (a.paint i).Cut) : (a.reset j).score i p = a.score i p := by
    have z : IsZeroA (a.paint i).gen := (air D).g.map_isZero
      ((Relay.f (res D).F).map_isZero (IsZeroA.zero _))
    have e : R.rank p.obj = 0 :=
      le_antisymm ((rk_mono (a := p) le_top).trans_eq ((Sb.rk_top _).trans
        ((len _).isZero z))) ((len _).sb_nonneg p)
    unfold Port.score
    erw [e, mul_zero, mul_zero]
    rfl
  have h : a.Valid := c.idle _
  change (a.reset j).Valid
  refine ⟨h.graph, fun ε e => ?_, fun ε e => ?_⟩
  · simp_rw [w]; exact h.upper ε e
  · simp_rw [w]; exact h.lower ε e

theorem col (h : a.Valid) (n : Col) : (a.col n).Valid := by
  induction n with
  | zero => exact c.zero _
  | one => exact h
  | plus n m i j => exact c.plus i j (by simp)

omit c in
theorem reset_score (a : Port D X) (j) (i) (p : (a.paint i).Cut) :
    (a.reset j).score i p = a.score i p + ↑((j i - a.c i) * rk p) := by
  change (a.paint i).d _ + ↑(j i * rk p) =
    (a.paint i).d _ + ↑(a.c i * rk p) + _
  rw [add_assoc, ← EReal.coe_add, sub_mul, add_sub_cancel]

omit c in
theorem reset_valid (h : a.Valid) (j : I → ℝ) {r} (e : Tendsto (j - a.c) U.f (𝓝 r)) :
    (a.reset j).Valid := by
  refine ⟨h.graph, fun ε hp => ?_, fun ε hp => ?_⟩
  · obtain ⟨v,w⟩ := h.upper ε hp
    obtain ⟨b,k⟩ := e.isBoundedUnder_le
    refine ⟨v + b, ?_⟩
    filter_upwards [w, show ∀ᶠ i in U.f, j i - a.c i ≤ b from k] with i hw hk p
    erw [reset_score]
    refine le_trans (add_le_add (hw p) (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right hk ((len _).sb_nonneg p)))) ?_
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (show v * rk p + ε + b * rk p ≤ (v+b) * rk p + ε from
      le_of_eq (by ring))
  · obtain ⟨v,w⟩ := h.lower ε hp
    obtain ⟨b,k⟩ := e.isBoundedUnder_ge
    refine ⟨v - b, ?_⟩
    filter_upwards [w, show ∀ᶠ i in U.f, b ≤ j i - a.c i from k] with i hw hk p
    erw [reset_score a j, reset_score a j]
    refine le_trans (add_le_add_left (hw p) _) ?_
    rw [add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
    apply add_le_add_right
    apply EReal.coe_le_coe_iff.mpr
    let t := len _ ((a.paint i).gen)
    erw [Sb.rk_top]
    change v * (t - rk p) + ε + (j i - a.c i) * rk p ≤
      (j i - a.c i) * t + ((v-b) * (t - rk p) + ε)
    have ht : rk p ≤ t := (rk_mono le_top).trans_eq (Sb.rk_top _)
    linear_combination mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ht)

theorem reset (h : a.Valid) (j : I → ℝ) {r} (e : Tendsto (j - a.c) U.f (𝓝 r)) :
    (a.reset j).Valid ∧ ∀ K, (a.reset j).d K = a.d K + ↑(r * rk K) := by
  refine ⟨reset_valid h j e, fun K => ?_⟩
  rw [← rope_d (a.reset j) c.v, ← rope_d a c.v]
  have val (p : (a.rope c.v).Cuts) (ep : (a.rope c.v).cut p = K) :
      ((a.reset j).rope c.v).value p = (a.rope c.v).value p + ↑(r * rk K) := by
    have tk := (h.calm c.v).stable.cut_rk p
    rw [ep] at tk
    have t := ((a.rope c.v).tendsto_value p).prodMk_nhds (EReal.tendsto_coe.mpr (e.mul tk))
    have q := (EReal.continuousAt_add (p := ((a.rope c.v).value p, ↑(r * rk K)))
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp t
    refine tendsto_nhds_unique (((a.reset j).rope c.v).tendsto_value p) (q.congr fun i => ?_)
    simp only [Function.comp_apply]
    erw [rope_score, rope_score, reset_score a j]
    rfl
  apply le_antisymm
  · refine iSup₂_le fun p ep => ?_
    rw [val p ep]
    exact add_le_add_left ((a.rope c.v).value_le p |>.trans_eq (congrArg _ ep)) _
  · obtain ⟨p, k⟩ := (h.calm c.v).wins c.l K
    rw [← k.val, ← val p k.eq]
    exact (((a.reset j).rope c.v).value_le p).trans_eq (congrArg _ k.eq)

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
