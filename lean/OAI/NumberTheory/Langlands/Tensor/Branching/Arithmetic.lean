module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Geometry
public import OAI.NumberTheory.Langlands.Tensor.CalibrationAPI
public import OAI.NumberTheory.Langlands.Tensor.CanopyBasic
import OAI.NumberTheory.Langlands.Tensor.ComparisonChange
import OAI.NumberTheory.Langlands.HeightInvariance

/-!
# Arithmetic rounds

Use one round per nonempty finite family of distinct finite places at
arbitrary scales. Cost is height normalized by total scaled place weight.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Arithmetic

open CategoryTheory.Langlands

open Finset

variable {X K : Type} [Field K] [NumberField K]

private def ht (x : Ticket X K) :=
  ∑' v : Place K, v.weight * fee v.tariff x

private theorem fee_mk (v : Place K)
    {α : Type} [Finite α] (A : Format X α) (t : α → K) (h) :
    fee v.tariff (⟨Test.mk A t,h⟩ : Ticket X K) = v.logF t := by
  rw [v.logF_eq]
  change (gross _ (Test.mk A t)).unbotD 0 = _
  rw [gross_mk]

private theorem ht_sum (x : Ticket X K) :
    HasSum (fun v : Place K => v.weight * fee v.tariff x) (ht x) := by
  rcases x with ⟨x,h⟩
  induction x using Test.ind with | _ A t =>
  simp only [ht,fee_mk]
  exact (hasSum_height t).summable.hasSum

private theorem ht_mk {α : Type} [Finite α] (A : Format X α) (t : α → K) (h) :
    ht (⟨Test.mk A t,h⟩ : Ticket X K) = height t := by
  simp only [ht,fee_mk]
  exact (hasSum_height t).tsum_eq

private theorem ht_mul (x y : Ticket X K) :
    ht (x*y) = ht x + ht y := by
  refine (ht_sum _).unique ?_
  simp only [fee_mul,mul_add]
  exact (ht_sum x).add (ht_sum y)

private def overhead (K : Type) [Field K] [NumberField K] :=
  ∑' v : Place K, v.weight * v.tariff.side

private theorem nonneg : 0 ≤ overhead K :=
  tsum_nonneg fun v => mul_nonneg v.weight_pos.le v.tariff.side_nonneg

private theorem ht_roll {Y ι : Type} [Fintype ι] (d : Deck ι) (f : Fold ι X Y)
    (x : Ticket X K) :
    ht (d.roll f x) ≤ d.mass * ht x + overhead K * d.err := by
  have h := ((ht_sum (d.roll f x)).sub ((ht_sum x).mul_left d.mass)).tsum_eq
  rw [←sub_le_iff_le_add', ←h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d.log_le_err nonneg)
  apply le_of_eq
  rw [overhead,←tsum_mul_right]
  refine tsum_congr fun v => ?_
  rw [fee_roll]
  ring

structure Panel (K : Type) [Field K] [NumberField K] where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  v : I → Place K
  injective : Function.Injective v
  scope : ∀ i, Scope.finite.includes (v i)
  c : I → ℝ
  pos : ∀ i, 0 < c i

attribute [instance] Panel.fin Panel.ne

variable (b : Panel K)

private def total := ∑ i, (b.v i).weight / b.c i

private theorem total_pos : 0 < total b :=
  sum_pos (fun i _ => div_pos (b.v i).weight_pos (b.pos i)) univ_nonempty

private def tariff (i) := (b.v i).tariffAt (b.c i) (b.pos i)

private theorem na (i) : (tariff b i).side = 0 := by
  have h := b.scope i
  unfold tariff
  cases e : b.v i
  · rfl
  · rw [e] at h; exact False.elim h

private theorem scale (i) : (tariff b i).scale = b.c i := by
  unfold tariff
  cases b.v i <;> rfl

private def round : Round K where
  Place := b.I
  tariff := tariff b
  na := na b
  weight i := (b.v i).weight / b.c i / total b
  pos i := div_pos (div_pos (b.v i).weight_pos (b.pos i)) (total_pos b)
  total := by rw [←sum_div]; exact div_self (total_pos b).ne'
  cost x := ht x / total b
  cost_mul x y := by rw [ht_mul,add_div]
  cost_map f x := by simp only [ht,fee_map]
  overhead := overhead K / total b
  nonneg := div_nonneg nonneg (total_pos b).le
  cost_roll d f x := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,←add_div]
    exact div_le_div_of_nonneg_right (ht_roll d f x) (total_pos b).le

private def plays (R : Round K) : Prop := ∃ b, round b = R

private theorem bill_iff (p : Price X K) (q : b.I → Price X K)
    {α : Type} [Finite α] (A : Format X α) (t : α → K) (h) :
    Grid.bill (round b) p q ⟨Test.mk A t,h⟩ ≤ 0 ↔
    ∑ i, (b.v i).weight * ((q i).deficit p (.id _) (tariff b i) A t) ≤ height t := by
  let x : Ticket X K := ⟨Test.mk A t,h⟩
  have e i : (q i).deficit p (.id _) (tariff b i) A t =
      deficit p (q i) (tariff b i) x / b.c i := by
    unfold Price.deficit
    rw [scale]
    congr 1
    rw [deficit,sub_sub_eq_add_sub]
    have : fee (tariff b i) x = ((tariff b i).vec t).unbotD 0 := by
      change (gross _ (Test.mk A t)).unbotD 0 = _
      rw [gross_mk]
    rw [this]; rfl
  erw [Grid.bill,sub_nonpos]
  change ∑ i : b.I, (b.v i).weight / b.c i / total b * deficit p (q i) (tariff b i) x ≤
    ht x / total b ↔ _
  rw [ht_mk]
  have e' i : (b.v i).weight / b.c i / total b * deficit p (q i) (tariff b i) x =
      ((b.v i).weight * ((q i).deficit p (.id _) (tariff b i) A t)) / total b := by
    rw [e]; ring
  simp only [e', ←sum_div, div_le_div_iff_of_pos_right (total_pos b)]

section Local

variable {p q : Price X K} {τ : Tariff K}

omit [NumberField K] in
private theorem deficit_iff (hp : p.Law .trivial) (hq : q.Law τ)
    {α : Type} [Finite α] (A : Format X α) (t : α → K) (h) :
    0 ≤ deficit p q τ ⟨Test.mk A t,h⟩ ↔ q.eval A t ≤ p.eval A t + τ.vec t := by
  rw [deficit, sub_nonneg, sub_le_iff_le_add, ← WithBot.coe_le_coe, WithBot.coe_add,
      ← value_cast hp, ← value_cast hq, ← fee_cast, ← gross_mk τ A]
  rfl

variable [PseudoMetricSpace X]

omit [NumberField K] in
private theorem allowed (hp : p.MetricLaw .trivial)
    (hq : q.Compares p (.id _) τ) : Local p τ q := by
  refine ⟨hq.toMetricLaw.toLaw,?_⟩
  rintro ⟨x,h⟩
  induction x using Test.ind with | _ A t =>
  exact (deficit_iff hp.toLaw hq.toMetricLaw.toLaw _ _ _).mpr (hq.bound A t)

omit [NumberField K] in
private theorem compares (hp : p.MetricLaw .trivial)
    (hq : Local p τ q) (hm : q.MetricLaw τ) (hna : τ.side = 0) :
    q.Compares p (.id _) τ := by
  refine ⟨hm,?_,fun h => ((ne_of_gt h) hna).elim⟩
  refine Price.DominatedBy.of_bound_nonarch hm.toWeakLaw hna ?_
  intro α _ A t
  change q.eval A t ≤ p.eval A t + τ.vec t
  by_cases h : Test.mk A t = 0
  · have : t = 0 := by simpa using h
    rw [hq.law.bot_iff.mpr this]
    exact bot_le
  exact (deficit_iff hp.toLaw hq.law A t h).mp (hq.dominated _)

end Local

section

variable [PseudoMetricSpace X] [SMul ℝ X] {p : Price X K}

private theorem of_witness (hp : p.MetricLaw .trivial) (hh : p.Homogeneous)
    (hw : p.SingleWitness .all) :
    Successful plays p := by
  refine ⟨hp,hh,?_⟩
  rintro _ ⟨b,rfl⟩ ⟨x,hx⟩
  induction x using Test.ind with | _ A t =>
  have ht : t ≠ 0 := fun h => hx (by simp [h])
  obtain ⟨q,hq,h⟩ := hw b.v b.injective
    (fun i => by cases b.v i <;> trivial) b.c b.pos A t ht
  exact ⟨q,fun i => allowed hp (hq i), sub_nonpos.mp
    ((bill_iff b p q A t hx).mpr h)⟩

private theorem witness (hp : Perfect plays p) : p.SingleWitness .finite := by
  intro ι _ v hv hs c hc _ α _ A t ht
  cases isEmpty_or_nonempty ι
  · refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, ?_⟩
    simpa using height_nonneg t
  let b : Panel K := ⟨ι,v,hv,hs,c,hc⟩
  have h : Test.mk A t ≠ 0 := by simpa
  obtain ⟨q,hq,hm,w⟩ := hp.witnesses (round b) ⟨b,rfl⟩ ⟨Test.mk A t,h⟩
  exact ⟨q,fun i => compares hp.metric (hq i) (hm i) ((round b).na i),
    (bill_iff b p q _ _ _).mp w⟩

end

public theorem canopy [PlacementAPI] [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI]
    [SingleWitnessAPI] (h : EuclideanBasic) : CanopyBasic := by
  intro E _ _ _ ι K _ _ _
  have s : EuclideanSuccess (plays (K:=K)) := by
    intro X _ _ _
    obtain ⟨p,hp,hh,hl⟩ := h X K
    exact ⟨p,of_witness hp hh (hp.singleWitness_iff.mpr hl)⟩
  have : Nonempty (Canopy E ι (Fin 3)) := ⟨0⟩
  obtain ⟨p,hp⟩ := perfect_canopy plays s E ι
  exact ⟨p,hp.metric,hp.homogeneous,hp.metric.singleWitness_iff.mp (witness hp)⟩

end OAI.NumberTheory.Langlands.Tensor.Branching.Arithmetic
