module

public import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic
public import OAI.NumberTheory.Langlands.Tensor.Separation
import OAI.NumberTheory.Langlands.Tensor.Move

/-! # Compact cone for comparison -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K] [Finite X] [Nonempty X]

theorem compactSpectrum [UpgradeAPI] (w : ℝ) : IsCompact (spectrum X K w) := by
  have e : spectrum X K w =
      {p | Gauge p .trivial (fun _ => w * Real.log 2)} ∩
      {p | ∀ x y, p (x*y) = p x + p y} ∩
      {p | p 2 = ↑(w * Real.log 2)} := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      refine ⟨⟨hp.gauge_of_add rfl hp.one (fun x y => ?_), hp.mul⟩, h⟩
      rw [← h]
      exact hp.add_le ..
    · exact fun ⟨⟨hp,hm⟩,h⟩ => ⟨(hp.weakLaw hm).law_of_nonarch rfl,h⟩
  rw [e]
  refine ((isCompact_gauge ..).inter_right ?_).inter_right
    (isClosed_eq (continuous_at_test _) continuous_const)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_at_test _) ((continuous_at_test _).add (continuous_at_test _))

open Filter

/-- Witness to non-strict comparison in the reverse direction. -/
structure Witness (p : Price X K) (R : Comparisons K) (c : ℝ) (x y : Test X K) : Prop where
  gauge : p.Gauge .trivial (fun _ => c)
  mono : ∀ ⦃u v⦄, R u v → p u ≤ p v
  two : ∀ z, p (2*z) = p z + ↑c
  le : p y ≤ p x

theorem witness_sep [UpgradeAPI] {R : Comparisons K} (hR : R.Rules)
    {x y : Test X K} (hx : x ≠ 0) (hy : y ≠ 0) {w}
    (h : ∀ n : ℕ, 0 < n → ∃ p, Witness p R (w * Real.log 2) (x^n) (y^n)) :
    ∃ p ∈ spectrum X K w, p.Respects R ∧ p y ≤ p x := by
  let c := w * Real.log 2
  have cone := (((cone_gauge (X := X) (K := K) .trivial (fun _ => c)).impose
    (fun u v a => R v u ∧ a = 0)).impose_one 1 2 c).impose_one 2 1 (↑(-c))
  obtain ⟨p,⟨⟨⟨hp,hr⟩,h2⟩,h1⟩,hm,hxy⟩ := cone.separate hy hx (d := 0)
    (((eventually_gt_atTop 0).mono (by
      intro n hn
      obtain ⟨q,hq⟩ := h n hn
      change Witness q R c .. at hq
      rw [mul_zero, WithBot.coe_zero]
      refine ⟨q,⟨⟨⟨hq.gauge,?_⟩,fun z => ?_⟩,fun z => ?_⟩,(add_zero _).trans_le hq.le⟩
      · rintro u v _ ⟨hr,rfl⟩ z
        rw [add_zero]
        exact hq.mono (hR.mul hr z)
      · rw [one_mul, hq.two]
      · rw [one_mul, hq.two, add_assoc, ← WithBot.coe_add, add_neg_cancel,
          WithBot.coe_zero, add_zero])).frequently)
  rw [WithBot.coe_zero, add_zero] at hxy
  refine ⟨p,⟨(hp.weakLaw hm).law_of_nonarch rfl,?_⟩,(respects_iff hR).mpr ?_,hxy⟩
  · change p 2 = ↑c
    rw [← zero_add (↑c : WithBot ℝ), ← hp.unit]
    apply le_antisymm h2.eval
    refine (add_le_add_left h1.eval _).trans ?_
    rw [add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]
  · intro u v huv
    exact (hr ⟨huv,rfl⟩).eval.trans_eq (add_zero _)

end OAI.NumberTheory.Langlands.Tensor.Price

end

/-!
# Separating witness by relative dyadic cost

Virtual cost: how many bits alongside y to obtain z, allowing extra
bits as catalyst (and negative costs). Unless x is obtainable from y
at zero cost with catalyst, gives a witness with x no cheaper than y.
-/


namespace OAI.NumberTheory.Langlands.Tensor.Dyadic

variable {X K : Type} [Field K] [Finite X] [Nonempty X]

def costs (R : Comparisons K) (c : ℝ) (y z : Test X K) : Set (WithBot ℝ) :=
  {r | ∃ i j : ℕ, R (2^i * z) (2^j * y) ∧ r = ↑(((j:ℝ) - i)*c)}

def q (R : Comparisons K) (c : ℝ) (y : Test X K) : Price X K :=
  fun z => sInf (costs R c y z)

variable {R : Comparisons K} (hR : R.Rules) {y : Test X K} (hy : y ≠ 0)

theorem lower (c : ℝ) {z} {i j : ℕ} (h : R (2^i * z) (2^j * y)) :
    q R c y z ≤ ↑(((j:ℝ) - i)*c) :=
  csInf_le (OrderBot.bddBelow _) ⟨i,j,h,rfl⟩

include hR hy

theorem nonempty (c : ℝ) (z) : (costs R c y z).Nonempty := by
  obtain ⟨k,hk⟩ := hR.bounded z hy
  exact ⟨_,0,k,by simpa, rfl⟩

variable {c : ℝ}

theorem limit {P : WithBot ℝ → Prop} {z} (hP : IsClosed {r | P r})
    (h : ∀ i j : ℕ, R (2^i * z) (2^j * y) → P ↑(((j:ℝ)-i)*c)) : P (q R c y z) := by
  refine closure_minimal ?_ hP
    (csInf_mem_closure (nonempty hR hy c z) (OrderBot.bddBelow _))
  rintro _ ⟨i,j,r,rfl⟩
  exact h i j r

theorem mono (c : ℝ) {u v} (h : R u v) : q R c y u ≤ q R c y v := by
  apply le_csInf (nonempty hR hy _ _)
  rintro _ ⟨i,j,r,rfl⟩
  exact lower c (hR.trans (hR.mul_l h _) r)

theorem two (c : ℝ) (z) : q R c y (2*z) = q R c y z + ↑c := by
  apply le_antisymm
  · refine limit hR hy (P := fun a => _ ≤ a + ↑c)
      (isClosed_le continuous_const (continuous_id.add continuous_const)) ?_
    intro i j r
    have : R (2^i * (2*z)) (2^(j+1) * y) := by
      rw [mul_left_comm, pow_succ', mul_assoc]
      exact hR.mul_l r _
    refine (lower c this).trans_eq ?_
    rw [← WithBot.coe_add]
    congr 1
    push_cast
    ring
  · apply le_csInf (nonempty hR hy _ _)
    rintro _ ⟨i,j,r,rfl⟩
    rw [← mul_assoc, ← pow_succ] at r
    refine (add_le_add_left (lower c r) _).trans_eq ?_
    rw [← WithBot.coe_add]
    congr 1
    push_cast
    ring

theorem add (c : ℝ) (u v) :
    q R c y (u+v) ≤ max (q R c y u) (q R c y v) + ↑c := by
  refine limit hR hy (P := fun a => _ ≤ max a _ + ↑c)
    (isClosed_le continuous_const ((continuous_id.max continuous_const).add continuous_const)) ?_
  intro i j r
  refine limit hR hy (P := fun a => _ ≤ max _ a + ↑c)
    (isClosed_le continuous_const ((continuous_const.max continuous_id).add continuous_const)) ?_
  intro k l s
  let m := max (k+j) (i+l)
  have h : R (2^(i+k) * (u+v)) (2^(m+1) * y) := by
    rw [mul_add, pow_succ', mul_assoc, two_mul]
    refine hR.add₂ (hR.trans ?_ (hR.mul (hR.bit (le_max_left _ _)) y))
      (hR.trans ?_ (hR.mul (hR.bit (le_max_right _ _)) y))
    · rw [add_comm i k, pow_add, pow_add, mul_assoc, mul_assoc]
      exact hR.mul_l r _
    · rw [pow_add, pow_add, mul_assoc, mul_assoc]
      exact hR.mul_l s _
  refine (lower c h).trans ?_
  rw [← WithBot.coe_max, ← WithBot.coe_add, WithBot.coe_le_coe]
  conv_rhs => rw [← max_add_add_right]
  rcases le_total (i+l) (k+j) with hle | hle
  · rw [show m = k+j from max_eq_left hle]
    refine le_max_of_le_left (le_of_eq ?_)
    push_cast; ring
  · rw [show m = i+l from max_eq_right hle]
    refine le_max_of_le_right (le_of_eq ?_)
    push_cast; ring

theorem zero (hc : 0 < c) : q R c y 0 = ⊥ := by
  have e := two hR hy c 0
  rw [mul_zero] at e
  by_contra h
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h
  rw [← ha, ← WithBot.coe_add, WithBot.coe_eq_coe] at e
  linarith

theorem finite {x} (hx : 0 ≤ q R c y x) : q R c y 1 ≠ ⊥ := by
  intro h
  obtain ⟨k,hk⟩ := hR.bounded x one_ne_zero
  have : ∀ n : ℕ, q R c y (2^n*1) = ⊥ := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ', mul_assoc, two hR hy, ih, WithBot.bot_add]
  exact (WithBot.bot_lt_coe (0:ℝ)).not_ge
    (hx.trans ((mono hR hy c hk).trans_eq (this k)))

public theorem witness {x} (hc : 0 < c)
    (hn : ∀ i : ℕ, ¬ R (2^i * x) (2^i * y)) :
    ∃ p, Price.Witness p R c x y := by
  have hx : 0 ≤ q R c y x := by
    apply le_csInf (nonempty hR hy _ _)
    rintro _ ⟨i,j,r,rfl⟩
    have : i < j := lt_of_not_ge fun h =>
      hn i (hR.trans r (hR.mul (hR.bit h) y))
    exact WithBot.coe_le_coe.mpr (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast this.le)) hc.le)
  have hy' : q R c y y ≤ 0 := by
    simpa using lower c (hR.refl ((2:Test X K)^0 * y))
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (finite hR hy hx)
  let p : Price X K := fun z => q R c y z + ↑(-a)
  have hm {u v} (h : R u v) : p u ≤ p v := add_le_add_left (mono hR hy _ h) _
  have h0 : p 0 = ⊥ := by
    dsimp [p]
    rw [zero hR hy hc, WithBot.bot_add]
  have hl := Price.MatrixLaw.of_rel h0 (fun _ _ h => hm (hR.of_restricts h))
  have h1 : p 1 = 0 := by
    dsimp [p]
    rw [← ha, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero]
  refine ⟨p,hl.gauge_of_add rfl h1 ?_,@hm,?_,add_le_add_left (hy'.trans hx) _⟩
  · intro u v
    dsimp [p]
    refine (add_le_add_left (add hR hy c u v) _).trans ?_
    rw [add_right_comm, max_add_add_right]
  · intro z
    simp only [p,two hR hy]
    exact add_right_comm ..

end OAI.NumberTheory.Langlands.Tensor.Dyadic

/-!
# Asymptotic comparison

Strict comparison yields a batch catalyst; repeat indefinitely.
Non-strict comparison by including an extra shared bit.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Comparisons.Rules

variable {X K : Type} [Field K] [Finite X] [Nonempty X]
  {R : Comparisons K} (hR : R.Rules)
  {x y : Test X K} (hy : y ≠ 0)

include hR hy

theorem catalyze {i b : ℕ} (hb : 0 < b) (h : R (2^i * x^b) (2^i * y^b)) :
    ∃ k : ℕ, ∀ n : ℕ, R (x^n) (2^k * y^n) := by
  choose k hk using fun n : ℕ => hR.bounded (2^i * x^n) (pow_ne_zero n hy)
  let l := (Finset.range b).sup k
  refine ⟨l,fun n => hR.trans ?_ (show R (2^i * x^n) (2^l * y^n) from ?_)⟩
  · simpa using hR.mul (hR.one_bit i) (x^n)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n b with hn|hn
    · refine hR.trans (hk n) (hR.mul (hR.bit ?_) _)
      exact Finset.le_sup (f := k) (Finset.mem_range.mpr hn)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul h _) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc (2^l)]
    exact hR.mul (ih m (by omega)) _

variable [UpgradeAPI] {w : ℝ} (hw : 0 < w)

include hw

private theorem strict_aux
    (h : ∀ p ∈ spectrum X K w, p.Respects R → p x < p y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x^n) (2^k * y^n) := by
  by_cases hx : x = 0
  · exact hR.catalyze hy (i := 0) (b := 1) one_pos
      (by rw [hx, pow_one, mul_zero]; exact hR.zero _)
  by_contra hn
  obtain ⟨p,hp,hr,hxy⟩ := Price.witness_sep (w := w) hR hx hy (fun n hn' =>
    Dyadic.witness hR (pow_ne_zero _ hy) (mul_pos hw (Real.log_pos (by norm_num)))
      (fun i h => hn (hR.catalyze hy hn' h)))
  exact (h p hp hr).not_ge hxy

theorem strict_proof (h : ∀ p ∈ spectrum X K w, p.Respects R → p x < p y) :
    ∃ m : ℕ, ∀ n : ℕ, R (x^n) ((m : Test X K)*y^n) := by
  obtain ⟨k,hk⟩ := strict_aux hR hy hw h
  exact ⟨2^k, fun n => by simpa using hk n⟩

theorem asymptotic_proof (h : ∀ p ∈ spectrum X K w, p.Respects R → p x ≤ p y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Real.log m ≤ n * ε ∧
      R (x^n) ((m : Test X K)*y^n) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*Real.log 2 / ε)
  have hm' : 0 < m := by
    exact_mod_cast (div_pos (mul_pos (by norm_num) hl) hε).trans hm
  have s (p) (hp : p ∈ spectrum X K w) (hr : p.Respects R) :
      p (x^m) < p (2 * y^m) := by
    have : p (x^m) ≤ p (y^m) := by
      rw [hp.1.pow, hp.1.pow, nat_mul_price, nat_mul_price]
      exact nsmul_le_nsmul_right (h p hp hr) _
    rw [hp.1.mul, hp.2]
    refine this.trans_lt ?_
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (mt hp.1.bot.mp (pow_ne_zero m hy))
    rw [← ha, ← WithBot.coe_add, WithBot.coe_lt_coe]
    linarith [mul_pos hw hl]
  obtain ⟨k,hk⟩ := strict_aux hR (mul_ne_zero Test.two_ne (pow_ne_zero _ hy)) hw s
  let n := k+1
  have hn : 0 < n := Nat.succ_pos _
  refine ⟨m*n, 2^(k+n), mul_pos hm' hn, by positivity, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_add]
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n from Nat.le_succ _)
    nlinarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hm).le (Nat.cast_nonneg (α := ℝ) n)]
  · rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul, pow_mul, mul_assoc, ← mul_pow]
    exact hk n

end OAI.NumberTheory.Langlands.Tensor.Comparisons.Rules
