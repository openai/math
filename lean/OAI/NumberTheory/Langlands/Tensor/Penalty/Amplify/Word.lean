module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.API
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Block
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Composition
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Powers
public import OAI.NumberTheory.Langlands.Tensor.Ops

/-!
# Homogeneous sectors in powers of scalar pressure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Finset Filter Topology

namespace Block
variable {I X K : Type} [Fintype I] [Field K]

abbrev Letter (I : Type) := ℕ × (I → ℕ)

def spec (x : X) (y : I → X) (A : ℝ) (s : I → ℝ) (f : I → ℕ → ℝ) :
    SFormat X (Letter I) :=
  (SFormat.single x (fun k : ℕ => A*k)).prod
    (SFormat.pi fun i => .single (y i) (fun k => s i*k + f i k))

def coeff (l : Letter I) : K := if l.1 = ∑ i, l.2 i then 1 else 0

def value (p : Price X K) (x : X) (y : I → X) (A : ℝ) (s : I → ℝ) (f : I → ℕ → ℝ) : EReal :=
  p.total (spec x y A s f) coeff

def word (b : Block I) (z : b.Idx) (j : b.W) : Letter I :=
  (z.1.val j, fun i => (z.2 i).val j)

lemma mem_word (b : Block I) (w : b.W → Letter I) :
    w ∈ Set.range b.word ↔
      ∑ j, (w j).1 = ∑ i, b.d i ∧ ∀ i, ∑ j, (w j).2 i = b.d i := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.1.property,fun i => (z.2 i).property⟩
  · rintro ⟨h,k⟩
    exact ⟨(⟨_,h⟩,fun i => ⟨_,k i⟩),rfl⟩

lemma word_coeff (b : Block I) (z : b.Idx) :
    ∏ j, coeff (b.word z j) = (mulK z : K) := by
  simp only [coeff,word,mulK,funext_iff,Finset.sum_apply]
  split_ifs with h
  · exact prod_eq_one fun j _ => ite_eq_left (h j)
  · obtain ⟨j,hj⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

lemma word_box (b : Block I) (x : X) (y : I → X) (A : ℝ) (s : I → ℝ) (f : I → ℕ → ℝ) :
    (fmt x y).Subbox (.pi fun _ => (spec x y A s f).fmt) b.word where
  fmt t u v := by
    simp [word,fmt,spec,Mon.ext_iff,funext_iff,forall_and]
    exact and_congr forall_comm (forall_comm.trans (forall_congr' fun _ => forall_comm))
  box := by
    intro w hw
    rw [mem_word]
    constructor
    · obtain ⟨w',e,h⟩ := hw x
      rw [← ((mem_word ..).mp e).1]
      exact sum_congr rfl fun j _ => by simpa using (h j).1
    · intro i
      obtain ⟨w',e,h⟩ := hw (y i)
      rw [← ((mem_word ..).mp e).2 i]
      exact sum_congr rfl fun j _ => by simpa using (h j).2 i

def bonus (b : Block I) (f : I → ℕ → ℝ) : Scores b.W b.d :=
  fun i a => ∑ j, f i (a.val j)

lemma word_score (b : Block I) (x : X) (y : I → X) (A : ℝ) (s : I → ℝ)
    (f : I → ℕ → ℝ) (z : b.Idx) :
    ∑ j, (spec x y A s f).score (b.word z j) =
      total (b.bonus f) z + b.linear A s := by
  simp only [spec,SFormat.prod_score,SFormat.single_score,SFormat.pi_score,
    finsum_eq_sum_of_fintype,word]
  rw [sum_add_distrib,sum_comm (s := univ) (t := (univ : Finset I))]
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,Mon.property]
  simp [total,bonus,linear,add_mul,sum_add_distrib,mul_sum]
  ring


lemma total_bonus_zero (b : Block I) : total (b.bonus 0) = fun _ => 0 := by
  ext; simp [total,bonus]

variable {p : Price X K} {τ : Tariff K} [ScoreAPI]
variable {x : X} {y : I → X} {A : ℝ} {s : I → ℝ} {f : I → ℕ → ℝ} {c : ℝ}

/-- Any homogeneous sector gives a lower bound on pressure, including
with arbitrary leg bonuses. -/
lemma score_le (hp : p.Law τ) (h : value p x y A s f ≤ c) (b : Block I) :
    p.score (fmt x y) mulK (total (b.bonus f)) + ↑(b.linear A s) ≤
      ↑((b.size : ℝ) * c) :=
  power_box_le hp h (b.word_box x y A s f) _ b.word_coeff _ _
    (fun z => (b.word_score x y A s f z).ge)

lemma rates_le (hp : p.Law τ) (h : value p x y A s 0 ≤ c) (b : Block I) :
    b.rate p x y A s ≤ c := by
  have e := score_le hp h b
  rw [total_bonus_zero,hp.score.const,WithBot.coe_zero,add_zero,← coe_raw b hp,
    ← WithBot.coe_add,WithBot.coe_le_coe] at e
  exact (div_le_iff₀' b.real_pos).mpr e

/-- A powered histogram sector as in the upper pressure test
fits into a homogeneous sector at the corresponding multidegree. -/
lemma le_of_rates (hp : p.Law τ) (h : ∀ b : Block I, b.rate p x y A s ≤ c) :
    value p x y A s 0 ≤ c := by
  apply total_le_of_power hp
  intro W _ _ β _ B g box l hl k
  let b : Block I := ⟨W, fun i => ∑ j, (g l j).2 i⟩

  have hroot : ∑ j, (g l j).1 = ∑ i, b.d i :=
    (sum_congr rfl (g := fun j => ∑ i, (g l j).2 i)
      (fun j _ => by simpa [coeff] using hl j)).trans sum_comm
  have fit (m : β) : ∃ z, g m = b.word z := by
    simp_rw [eq_comm (a := g m)]
    apply (b.mem_word _).mpr
    constructor
    · obtain ⟨e,he⟩ := k m x
      apply Eq.trans _ hroot
      exact Fintype.sum_equiv e _ _ fun j => by simpa using (he j).1
    · intro i
      obtain ⟨e,he⟩ := k m (y i)
      change ∑ j : W, _ = ∑ j, (g l j).2 i
      exact Fintype.sum_equiv e _ _ fun j => by simpa using (he j).2 i
  choose z ez using fit
  have sub := factor_subbox box (b.word_box x y A s 0) z ez
  have fee : ∑ j, (spec x y A s 0).score (g l j) = b.linear A s := by
    rw [ez l]
    simpa [total_bonus_zero] using b.word_score x y A s 0 (z l)
  rw [fee]
  apply le_trans (add_le_add_left (eval_subbox hp sub (u := mulK)
    (fun m => by rw [ez m]; exact (b.word_coeff _).symm)) _)
  rw [← coe_raw b hp,← WithBot.coe_add,WithBot.coe_le_coe]
  exact (div_le_iff₀' b.real_pos).mp (h b)

section Limit

variable {P C : ℝ} {L d : I → ℝ}

/-- Approached simultaneously in price and density. -/
def Realizes (p : Price X K) (x : X) (y : I → X) (A : ℝ) (s : I → ℝ)
    (P : ℝ) (d : I → ℝ) : Prop :=
  ∃ b : ℕ → Block I, Tendsto (size ∘ b) atTop atTop ∧
    Tendsto (fun k => (b k).rate p x y A s) atTop (𝓝 P) ∧
    Tendsto (fun k => (b k).density) atTop (𝓝 d)

lemma realize (hp : p.Law τ) (h0 : value p x y A s 0 ≤ P)
    (hL : ∀ᶠ v in 𝓝 (0 : I → ℝ), 0 ≤ v →
      ↑(P + ∑ i, L i * v i) ≤ value p x y A (s+v) 0)
    (he : ∃ ε : ℝ, 0 < ε ∧ value p x y A (fun i => s i + ε) 0 < ⊤) :
    ∃ d, 0 ≤ d ∧ L ≤ d ∧ Realizes p x y A s P d := by
  obtain ⟨ε,pos,e⟩ := he
  obtain ⟨c,ce,_⟩ := EReal.exists_between_coe_real e
  apply (packs hp x y A s).extract (C := c) (rates_le hp h0) _ pos
  · intro b
    exact (b.rate_add p x y A s (fun _ => ε)).ge.trans (rates_le hp ce.le b)

  · filter_upwards [hL] with v hv nn t ht
    apply EReal.coe_le_coe_iff.mp
    apply (hv nn).trans
    apply le_of_rates hp
    intro b; rw [rate_add]; exact ht b

lemma Realizes.support (hr : Realizes p x y A s P d) (hp : p.Law τ) (v : I → ℝ) :
    ↑(P + ∑ i, d i * v i) ≤ value p x y A (s+v) 0 := by
  obtain ⟨b,_,p_lim,d_lim⟩ := hr
  apply le_of_not_gt
  intro h
  obtain ⟨c,e,cl⟩ := EReal.exists_between_coe_real h
  apply not_le_of_gt cl
  rw [EReal.coe_le_coe_iff]
  refine le_of_tendsto' (p_lim.add (tendsto_finsetSum _ fun i _ =>
    (tendsto_pi_nhds.mp d_lim i).mul_const (v i))) (fun k => ?_)
  exact ((b k).rate_add p x y A s v).ge.trans (rates_le hp e.le _)

open scoped BigOperators
variable [Penalty.API]

lemma gain (hp : p.Law τ) (hc : Loss τ C) (h : value p x y A s f ≤ c) (b : Block I) :
    b.rate p x y A s + ∑ i, (compositionMean b.size (b.d i) (f i)
      - C * Real.sqrt (b.density i)) ≤ c := by
  have err (i) : C * Real.sqrt (Fintype.card b.W * (b.d i : ℝ)) =
      b.size * (C * Real.sqrt (b.density i)) := by
    have : (Fintype.card b.W : ℝ) * (b.d i : ℝ) =
        (b.size : ℝ)^2 * b.density i := by
      change (b.size : ℝ) * _ = _
      rw [density,sq,mul_assoc,mul_div_cancel₀ _ b.real_pos.ne']

    rw [this,Real.sqrt_mul (by positivity),Real.sqrt_sq b.real_pos.le]
    ring
  have mean (i) : 𝔼 a, b.bonus f i a =
      b.size * compositionMean b.size (b.d i) (f i) := expect_sum_fn _ _
  have fin := Penalty.API.penalty hp hc x y (b.bonus f)
  simp_rw [← b.coe_raw hp,mean,err,← mul_sum] at fin
  -- Add linear fees, budgeted by the scalar price.
  have paid := add_le_add_left fin (↑(b.linear A s) : WithBot ℝ)
  rw [add_right_comm (p.score _ _ _)] at paid
  have both := paid.trans (add_le_add_left (score_le hp h b) _)
  simp only [← WithBot.coe_add,WithBot.coe_le_coe] at both
  apply (mul_le_mul_iff_right₀ b.real_pos).mp
  rw [mul_add,rate,mul_div_cancel₀ _ b.real_pos.ne',sum_sub_distrib,mul_sub,← mul_sum]
  linarith

lemma Realizes.gain (hr : Realizes p x y A s P d) (hp : p.Law τ)
    (hd : 0 ≤ d) (hc : Loss τ C) (hf : ∀ i, Slow (f i)) :
    ↑(P + ∑ i, (geo (d i) (f i) - C * Real.sqrt (d i))) ≤ value p x y A s f := by
  obtain ⟨b,n_lim,p_lim,d_lim⟩ := hr
  apply le_of_not_gt
  intro h
  obtain ⟨c,e,cl⟩ := EReal.exists_between_coe_real h
  apply not_le_of_gt cl
  rw [EReal.coe_le_coe_iff]
  have m_lim (i) :
      Tendsto (fun k => compositionMean (b k).size ((b k).d i) (f i))
        atTop (𝓝 (geo (d i) (f i))) :=
    tendsto_compositionMean (hd i) n_lim (tendsto_pi_nhds.mp d_lim i) (hf i)
  exact le_of_tendsto' (p_lim.add (tendsto_finsetSum _ fun i _ =>
    (m_lim i).sub ((tendsto_pi_nhds.mp d_lim i).sqrt.const_mul C)))
    (fun k => Block.gain hp hc e.le (b k))

end Limit
end Block

variable [SheetAPI]
variable {I X K : Type} [Fintype I] [Field K] {p : Price X K} {τ : Tariff K}
  {x : X} {y : I → X} {A : ℝ} {s : I → ℝ} {f : I → ℕ → ℝ}

lemma cost_perturb (hp : p.Law τ) :
    p.cost (Pressure.sheet x y (fun k => A*k) (fun i k => s i*k + f i k)) =
      Block.value p x y A s f := hp.sheet.cost_mk _ _

lemma cost_val (hp : p.Law τ) :
    cost p x y A s = Block.value p x y A s 0 := by
  rw [← cost_perturb hp]
  simp [cost]

theorem api [ScoreAPI] [Penalty.API] : API where
  amplify hp hτ h0 hL he := by
    simp_rw [cost_val hp] at h0 hL he ⊢
    obtain ⟨d,hd,hle,hr⟩ := Block.realize hp h0.le hL he
    refine ⟨d,hd,hle,hr.support hp,fun f hf => ?_⟩
    rw [cost_perturb hp]
    exact hr.gain hp hd hτ hf

end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
