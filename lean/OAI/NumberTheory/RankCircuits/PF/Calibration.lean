module

public import OAI.NumberTheory.RankCircuits.PF.Pattern
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch
public import OAI.NumberTheory.RankCircuits.MNP

/-! Calibrating visible wire distances. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

lemma wire_nz (K : Type) [Field K] : wire Bool K ≠ 0 :=
  Function.ne_iff.mpr ⟨(true,true), by simp [wire]⟩

def cable (K : Type) [Field K] (a b : S) : Stock (Goods S K) :=
  (log 2)⁻¹ • lot (pack (Layout.wire a b Bool) (wire_nz K))

def net (K : Type) [Field K] [Fintype V] (i : V → S)
    (y : V × V → ℝ) : Stock (Goods S K) :=
  ∑ e, y e • cable K (i e.1) (i e.2)

variable [Fintype V]

lemma net_nn (K : Type) [Field K] (i : V → S) {y} (h : 0 ≤ y) :
    0 ≤ net K i y :=
  Finset.sum_nonneg (fun e _ =>
    smul_nonneg (h e) (smul_nonneg (inv_nonneg.mpr log2pos.le) (lot_nn _)))

section

variable {v : AbsoluteValue K ℝ} {na k} (p : QPrice S v na k)

lemma value_cable (a b) : bill (value p) (cable K a b) = p.dist a b := by
  rw [cable,map_smul,bill_lot,value_pack,QPrice.real,p.val_wire]
  simp only [WithBot.unbotD_coe,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,
    smul_eq_mul]
  cash


lemma value_net (i : V → S) (y) :
    bill (value p) (net K i y) = ∑ e, y e * p.dist (i e.1) (i e.2) := by
  simp [net,value_cable]

end

structure Calibrated (P : Market V S) (d : V → V → ℝ) (δ : ℝ) : Prop where
  upper (y) (lo : 0 ≤ y) (hi : ∀ e, y e ≤ 2) :
    P.cold.Q (net ℂ P.inc y) ≤ (∑ e, y e * d e.1 e.2) + δ
  lower :
    (∑ e : V × V, d e.1 e.2) - δ ≤ P.cold.Q (net ℂ P.inc 1)

open Filter

private lemma degrees {I : Type} [Fintype I] {d : I → ℝ} (h : ∀ e, 0 ≤ d e)
    (hs : 0 < ∑ e, d e) {η : ℝ} (hη : 0 < η) (b : ℝ) :
    ∃ (n : ℕ) (m : ℝ) (k : I → ℕ), 0 < n ∧ 0 < m ∧ m = n * log 2 * ∑ e, d e ∧
      ∀ e, 0 < k e ∧ d e * (k e * log 2) ≤ m - b ∧ m ≤ (d e + η) * (k e * log 2) := by
  let f (n : ℕ) := n * log 2 * ∑ e, d e
  have tf : Tendsto f atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const log2pos).atTop_mul_const hs
  let k n e := ⌈f n / ((d e + η)*log 2)⌉₊

  have ev : ∀ᶠ n in atTop, ∀ e, b + d e * log 2 ≤
      f n / ((d e + η)*log 2) * (η * log 2) := by
    refine eventually_all.mpr (fun e => ?_)
    exact ((tf.atTop_div_const (by cash [h e])).atTop_mul_const (by cash)).eventually
      (eventually_ge_atTop _)
  obtain ⟨n,hlo,hn,hf⟩ := (ev.and ((eventually_gt_atTop 0).and
    (tf.eventually (eventually_gt_atTop 0)))).exists
  refine ⟨n,f n,k n,hn,hf,rfl, fun e => ?_⟩
  have eq := div_mul_cancel₀ (f n) (show (d e + η)*log 2 ≠ 0 by cash [h e])
  dsimp only [k]
  refine ⟨Nat.ceil_pos.mpr (by cash -zeta [h e]), ?_, ?_⟩
  · cash -zeta [h e, hlo e, d e * log 2]
  · cash -zeta [h e]

variable [Nonempty V] [Fintype S] [Nonempty S]

theorem calibrate (i : V → S) (hi : ∃ f, f ∘ i = id)
    {d} (hd : Modular.Distances V d) (hs : 0 < ∑ e : V × V, d e.1 e.2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Market V S, P.inc = i ∧ Calibrated P d δ := by
  obtain ⟨W,q,hq,eq⟩ := hd
  let p := QPrice.ofUnitPrice q
  have hp a b : p.dist a b = d a b := by
    rw [eq,p.dist_eq]
    exact QPrice.ofPrice_width _ _ _ (by simp)

  have hc : (0:ℝ) < Fintype.card (V × V) := by positivity
  let η := δ / (2 * (Fintype.card (V × V):ℝ))
  have hη : 0 < η := by cash
  let b := p.width Finset.univ * log (Fintype.card (V × V)) + 1
  obtain ⟨n,m,k,hn,hm,em,hk⟩ :=
    degrees (d := fun e : V × V => d e.1 e.2)
      (fun e => by rw [← hp]; exact p.dist_nonneg ..) hs hη b
  let A (e : V × V) := Pattern.line e.1 e.2 (k e)
  let D := Pattern.pi (fun e : V × V => Pattern.line e.1 e.2 n)
  let Y := Pattern.group A
  have hD : D.cost p = m := by
    simp only [D, Pattern.cost_pi, Pattern.cost_line, hp, ← Finset.sum_mul]
    cash
  have hY : Y.cost p < m := by
    have ha e : (A e).cost p ≤ m - b := by
      simpa [A, Pattern.cost_line, hp] using (hk e).2.1
    exact lt_of_le_of_lt (Pattern.group_le A p ha) (by cash)
  have hsep : ¬ Modular.Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ) := by
    intro h
    have : D.cost p ≤ Y.cost p := by
      rw [← WithBot.coe_le_coe, ← Pattern.val, ← Pattern.val]
      exact hq h
    cash
  let r := ((n:ℝ)*log 2)⁻¹
  have hr : 0 < r := by cash
  obtain ⟨P,eY,ei,ePm,v⟩ := Market.separate hsep hm hr hδ i hi
  refine ⟨P,ei, ?_⟩

  constructor
  · intro y hlo hhi
    let k' (e : V × V) := k e * log 2
    have kp e : 0 < k' e := by cash [(hk e).1]
    let t := ∑ e, y e / k' e
    have yp e : 0 ≤ y e := hlo e
    have tp : 0 ≤ t := Finset.sum_nonneg (fun e _ => div_nonneg (yp e) (kp e).le)
    calc
      _ ≤ P.cold.Q (t • lot (Y.place ℂ P.inc)) := by
        apply P.cold.mono (net_nn ℂ _ hlo) (smul_nonneg tp (lot_nn _))
        intro z
        rw [value_net, map_smul,bill_lot, Pattern.value_place, smul_eq_mul,
          show t = ∑ e, y e / k' e from rfl, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro e _
        have h : (A e).cost (z.pull P.inc) ≤ Y.cost (z.pull P.inc) :=
          Pattern.le_group ..
        simp only [A,Pattern.cost_line,QPrice.pull_dist] at h
        change _ * k' e ≤ _ at h
        cash -zeta only [yp e,kp e,h]
      _ ≤ m * t := by
        rw [← eY, ← ePm]; exact P.cold.Q_pattern rfl tp
      _ ≤ ∑ e, (y e * d e.1 e.2 + 2*η) := by
        unfold t
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e _
        have h : m ≤ (d e.1 e.2 + η) * k' e := (hk e).2.2
        cash -zeta only [h,kp e,hη,yp e,hhi e, y e * (d e.1 e.2 + η)]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        cash only [hc]

  · have e : r*m = ∑ e : V × V, d e.1 e.2 := by rw [em]; cash only [hn]
    rw [← e, ei]
    refine v.trans (P.cold.mono (smul_nonneg hr.le (lot_nn _))
      (net_nn _ _ (fun _ => zero_le_one)) ?_)
    intro z
    simp only [map_smul,bill_lot,Pattern.value_place,D,Pattern.cost_pi,Pattern.cost_line,
      QPrice.pull_dist,← Finset.sum_mul,smul_eq_mul,value_net,Pi.one_apply,one_mul]
    cash only [hn]

end OAI.NumberTheory.RankCircuits.PF
