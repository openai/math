module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Codec
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Flow (Ctx Test)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S} {I α : Type} [Fintype I]

variable [Laws P]

lemma grouped (x : Desk P α) (v : FinPlace F) (k : ℕ) (s : ℝ)
    (f : α → I → 𝓞 K) (cost : ℝ)
    (h : ∀ i, Local.AddBound x v k s (fun a => f a i) cost)
    (t) :
    x.ctx.Q (some v) 0 (t + Test.exact s (mods (v.1.val^k) f)) ≤
      x.ctx.Q (some v) 0 t + Fintype.card I * cost := by
  classical
  let U (i : I) : Test (ports S (some v)) α :=
    Test.exact s fun a => mods (v.1.val^k) f a i
  have le (b : Finset I) : x.ctx.Q (some v) 0 (t + ∑ i ∈ b, U i) ≤
      x.ctx.Q (some v) 0 t + b.card * cost := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i b hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_comm (U i), ← add_assoc]
      refine (h i _).trans ?_
      cash
  rw [← Finset.card_univ]
  refine (x.ctx.Q_mono _ _ ?_).trans (le Finset.univ)
  apply add_le_add le_rfl
  exact Test.exact_le.mpr fun _ _ a =>
    funext fun i => a.eq (Test.le_sum (T := U) (Finset.mem_univ i))

lemma grouped0 (x : Desk P α) (v : FinPlace F) (k : ℕ) (s : ℝ)
    (f : α → I → 𝓞 K) (cost : ℝ)
    (h : ∀ i, Local.AddBound x v k s (fun a => f a i) cost)
    : x.ctx.Q (some v) 0 (Test.exact s (mods (v.1.val^k) f)) ≤
      Fintype.card I * cost := by
  simpa using grouped x v k s f cost h 0

lemma charge (x : Desk P α) (v : FinPlace F) (k : ℕ) {s : ℝ} (hs : 0 < s)
    (f : α → I → 𝓞 K) (hf : Function.Injective f) (cost : ℝ)
    (h : ∀ i, Local.AddBound x v k s (fun a => f a i) (s * cost)) :
    x.e ≤ Config.rangeLog (highs (v.1.val^k) f) + Fintype.card I * cost := by
  let q := v.1.val^k
  have h₁ := grouped x v k s f _ h (Test.exact s (highs q f))
  rw [← Ctx.Q_pair, x.ctx.Q_exact_inj (some v) 0 (f := fun a => (highs q f a, mods q f a)) (fun _ => hs.le)
    (fun _ _ e => hf (recover_many (Prod.mk.inj e).2 (Prod.mk.inj e).1))] at h₁
  change (∑ _ : Unit, (s - 0) * x.e) ≤ _ at h₁
  rw [Fintype.sum_unique, sub_zero] at h₁
  have h₂ := (Flow.Laws.aligned x.ctx (some v) _ hs.le _).trans
    (mul_le_mul_of_nonneg_left (x.H_le (highs q f)) hs.le)
  cash

variable [IsGalois ℚ K] [Rebates P]

lemma one_cap (ι : K →+* F) (m : ℕ) (p : Nat.Primes) (hp : ¬ (p.val : ℤ) ∣ discr K)
    (x : Batch P K) (b : Band) (hb : b.b ≤ 2*b.a) (tag : x.Tagged ι b m)
    (budget : ℝ)
    (high : Config.rangeLog (highs (p.val^m) x.signal) ≤
      x.N * (budget - finrank ℚ K * log (p.val^m : ℕ))) :
    x.e ≤ budget - m*b.ell := by
  have lp : 0 < log p.val := log_pos (by cash [p.property.two_le])
  obtain ⟨s,hs,h⟩ := exists_between (div_pos lp b.pos')
  let v : FinEmb F p := Classical.ofNonempty
  have c := charge x.desk ⟨p,v⟩ m hs x.signal x.inj _ (fun i =>
    (Rebates.rebate K p hp v).tag _ b hb m ι _ (tag i) s hs ((lt_div_iff₀ b.pos').mp h))
  rw [Nat.cast_pow, log_pow] at high
  change x.desk.e ≤ Config.rangeLog (highs (p.val^m) x.signal) + x.N * _ at c
  rw [Batch.e, div_le_iff₀ x.N_pos]
  cash

variable (P)

theorem caps (ι : K →+* F) (m : ℕ) : ∃ T : ℝ, 0 ≤ T ∧ Caps P ι m T := by
  obtain ⟨n,h,hn⟩ := Nat.exists_infinite_primes ((discr K).natAbs + 1)
  let p : Nat.Primes := ⟨n,hn⟩
  have hp : ¬ (p.val : ℤ) ∣ discr K := by
    intro d
    have : n ≤ (discr K).natAbs := Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero K)
    exact Nat.not_lt_of_ge this h
  obtain ⟨T,hT⟩ := safe_exists (K := K) (pow_pos p.property.pos m)
  refine ⟨T,hT.nn,?_,?_⟩
  · intro x b hb tag w hw
    have := x.desk.finite
    have := x.desk.nonempty
    apply one_cap ι m p hp x b hb tag
    cash [hT.box (scale_guard w T) x.signal hw] unfold [Batch.N]
  · intro x b hb tag w hw
    have := x.desk.finite
    have := x.desk.nonempty
    exact one_cap ι m p hp x b hb tag _ (hT.rms w x.signal hw)

end OAI.NumberTheory.RankCircuits.DES
