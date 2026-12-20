module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Fee
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exposing a face with frequent good budgets

We need to minimize a functional of the (possibly noncompact, not
necessarily bounded) set of model budget vectors. It should be a limit
of increasing fees, coercive in countably many directions, and **all**
minimizers must be often cheap on a given sequence of requests. We give
a Simons-type construction: take a rapidly weighted series, each term
chosen among possible tail combinations to nearly maximize the minimum
of the new partial sum. Concavity (in the choice of fee) gives a bound on
how much the minimum increases. A small coercive component can be built
into the choice at each step.

This is a variant of the budget optimization step in tensorization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor

open Filter Topology
variable {B M : Type*}

/-- Data to minimize over models. -/
structure Exposure (b : M → B → ℝ) (g : ℕ → (B → ℝ) → ℝ) (need : Set B) where
  K : ℕ → (B → ℝ) → ℝ
  fee : ∀ n, IsFee (K n)
  mono (m) : Monotone (fun n => K n (b m))
  lower : ℕ → ℝ
  goal : ℝ
  bound (n m) : lower n ≤ K n (b m)
  limit : Tendsto lower atTop (𝓝 goal)
  approx (n) {c} : goal < c → ∃ m, K n (b m) < c
  control : ∀ i ∈ need, ∃ n, ∃ C : ℝ, ∀ m, K n (b m) ≤ goal + 1 → b m i ≤ C
  often (m) : (∀ n, K n (b m) ≤ goal) → ∃ᶠ n in atTop, g n (b m) ≤ 2

namespace Simons

structure Problem (M B : Type*) where
  b : M → B → ℝ
  nn : ∀ m, 0 ≤ b m
  cheap : M
  g : ℕ → (B → ℝ) → ℝ
  fee : ∀ n, IsFee (g n)
  bound : ∀ n, g n (b cheap) ≤ 1
  p : ℕ → (B → ℝ) → ℝ
  test : ∀ n, IsFee (p n)

namespace Problem
variable (P : Problem M B)

structure Cand (n : ℕ) (f : (B → ℝ) → ℝ) : Prop where
  fee : IsFee f
  bound : f (P.b P.cheap) ≤ 5/4
  control : ∃ c : ℝ, 0 < c ∧ ∀ m, c * P.p n (P.b m) ≤ f (P.b m)
  catch_all : ∀ m, (∀ k ≥ n, 2 ≤ P.g k (P.b m)) → 2 ≤ f (P.b m)

lemma candidate (n) : Nonempty {f | P.Cand n f} := by
  let x := P.p n (P.b P.cheap)
  have hx : 0 ≤ x := (P.test n).nonneg (P.nn _)
  let c := 1 / (4 * (x + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(⟨fun y => P.g n y + c * P.p n y, ?_⟩)⟩
  constructor
  · exact (P.fee n).add ((P.test n).const_mul hc.le)
  · have : c * x ≤ 1/4 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    dsimp [x] at this ⊢
    linarith [P.bound n]
  · exact ⟨c, hc, fun m => le_add_of_nonneg_left ((P.fee n).nonneg (P.nn m))⟩
  · intro m hm
    exact (hm n le_rfl).trans (le_add_of_nonneg_right
      (mul_nonneg hc.le ((P.test n).nonneg (P.nn m))))

lemma Cand.mix {P : Problem M B} {n f f'} (h : P.Cand n f) (h' : P.Cand (n+1) f') :
    P.Cand n (fun x => 8/9 * f x + 1/9 * f' x) where
  fee := (h.fee.const_mul (by norm_num)).add (h'.fee.const_mul (by norm_num))
  bound := by linarith [h.bound, h'.bound]
  control := by
    obtain ⟨c, hc, hcn⟩ := h.control
    refine ⟨8/9 * c, by positivity, fun m => ?_⟩
    linarith [hcn m, h'.fee.nonneg (P.nn m)]
  catch_all m hm := by
    linarith [h.catch_all m hm, h'.catch_all m (fun k hk => hm k (by omega))]

def low (k : (B → ℝ) → ℝ) := ⨅ m, k (P.b m)

lemma low_le {k} (hk : IsFee k) (m) : P.low k ≤ k (P.b m) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (fun i => hk.nonneg (P.nn i))⟩ m

lemma le_low {k r} (h : ∀ m, r ≤ k (P.b m)) : r ≤ P.low k :=
  have := Nonempty.intro P.cheap
  le_ciInf h

def weight (n : ℕ) : ℝ := (1/8)^n
lemma weight_pos (n) : 0 < weight n := by unfold weight; positivity
lemma weight_succ (n) : weight (n+1) = weight n * (1/8) := pow_succ _ _

def err (n : ℕ) : ℝ := weight n * (1/2)^n / 72

def step (n : ℕ) (k f : (B → ℝ) → ℝ) (x : B → ℝ) : ℝ := k x + weight n * f x

lemma step_fee {n} {k f : (B → ℝ) → ℝ} (hk : IsFee k) (hf : IsFee f) :
    IsFee (step n k f) :=
  hk.add (hf.const_mul (weight_pos n).le)

lemma exists_opt (n) (k : (B → ℝ) → ℝ) :
    ∃ f, P.Cand n f ∧ (IsFee k → ∀ f', P.Cand n f' →
      P.low (step n k f') ≤ P.low (step n k f) + err n) := by
  let v (f : {f | P.Cand n f}) := P.low (step n k f)
  have := P.candidate n
  have : 0 < err n := by have := weight_pos n; unfold err; positivity
  obtain ⟨f, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup v) this)
  refine ⟨f, f.2, fun hk f' hf' => le_trans (le_ciSup (f := v) ?_ ⟨_, hf'⟩) (by
    exact (sub_lt_iff_lt_add.mp h).le)⟩
  use k (P.b P.cheap) + weight n * (5/4)
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  apply (P.low_le (step_fee hk hj.fee) P.cheap).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hj.bound (weight_pos n).le)

def K : ℕ → (B → ℝ) → ℝ
  | 0 => fun _ => 0
  | n+1 => step n (K n) (P.exists_opt n (K n)).choose

def pick (n) := (P.exists_opt n (P.K n)).choose

lemma recK (n x) : P.K (n+1) x = P.K n x + weight n * P.pick n x := rfl

lemma cand (n) : P.Cand n (P.pick n) := (P.exists_opt n _).choose_spec.1

lemma K_fee (n) : IsFee (P.K n) := by
  induction n with
  | zero => exact IsFee.const le_rfl
  | succ n ih => exact step_fee ih (P.cand n).fee

lemma mono (m) : Monotone (fun n => P.K n (P.b m)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [P.recK]
  exact le_add_of_nonneg_right (mul_nonneg (weight_pos _).le ((P.cand n).fee.nonneg (P.nn m)))

def F (n) := P.low (P.K n)

lemma floor (n m) : P.F n ≤ P.K n (P.b m) := P.low_le (P.K_fee n) _

lemma monoF : Monotone P.F := fun i _ h =>
  P.le_low (fun m => (P.floor i m).trans (P.mono m h))

lemma opt {n f} (h : P.Cand n f) :
    P.low (step n (P.K n) f) ≤ P.F (n+1) + err n :=
  (P.exists_opt n _).choose_spec.2 (P.K_fee n) _ h

lemma increment (n) :
    P.F (n+1) - P.F n ≤ weight n * (3/2 - (1/2)^n / 4) := by
  induction n with
  | zero =>
    have a : 0 ≤ P.F 0 := P.le_low (fun _ => le_refl (0 : ℝ))
    have b := P.floor (0+1) P.cheap
    rw [P.recK] at b
    norm_num [K, weight] at b ⊢
    linarith [(P.cand 0).bound]
  | succ n ih =>
    have comparison :
        8/9 * P.F (n+1+1) + 1/9 * P.F n ≤ P.F (n+1) + err n := by
      apply le_trans _ (P.opt ((P.cand n).mix (P.cand (n+1))))
      refine P.le_low fun m => ?_
      have e := P.floor (n+1+1) m
      rw [P.recK, P.recK, weight_succ] at e
      unfold step
      linarith only [e, P.floor n m]
    rw [weight_succ, pow_succ]
    unfold err at comparison
    linarith only [ih, comparison]

lemma tail (n k) : P.F k ≤ P.F n + weight n * (7/4) := by
  have h : Antitone (fun n => P.F n + weight n * (7/4)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [weight_succ]
    linarith [P.increment n, weight_pos n,
      mul_pos (weight_pos n) (show 0 < (1/2 : ℝ)^n by positivity)]
  apply le_trans (P.monoF (le_max_right n k))
  apply le_trans _ (h (le_max_left n k))
  exact le_add_of_nonneg_right (mul_nonneg (weight_pos _).le (by norm_num))

lemma bdd : BddAbove (Set.range P.F) := ⟨_, Set.forall_mem_range.mpr (P.tail 0)⟩

def exposure (need : Set B) (hp : ∀ i ∈ need, ∃ n, P.p n = (fun x => x i)) :
    Exposure P.b P.g need where
  K := P.K
  fee := P.K_fee
  mono := P.mono
  lower := P.F
  goal := iSup P.F
  bound := P.floor
  limit := tendsto_atTop_ciSup P.monoF P.bdd
  approx n _ hc :=
    have := Nonempty.intro P.cheap
    exists_lt_of_ciInf_lt ((le_ciSup P.bdd n).trans_lt hc)
  control i hi := by
    obtain ⟨n, hn⟩ := hp i hi
    obtain ⟨c, hc, hc'⟩ := (P.cand n).control
    rw [hn] at hc'
    refine ⟨n+1, (iSup P.F + 1 - P.F n) / (weight n * c), fun m hm => ?_⟩
    rw [P.recK] at hm
    rw [le_div_iff₀ (mul_pos (weight_pos n) hc)]
    linarith only [hm, P.floor n m, mul_le_mul_of_nonneg_left (hc' m) (weight_pos n).le]
  often m hm := by
    refine frequently_atTop.2 fun n => ?_
    by_contra! h
    have high := (P.cand n).catch_all m (fun k hk => (h k hk).le)
    have low := (hm (n+1)).trans (ciSup_le (P.tail n))
    rw [P.recK] at low
    nlinarith [P.floor n m, weight_pos n]

end Problem
end Simons

lemma exists_exposure {b : M → B → ℝ} (nn : ∀ m, 0 ≤ b m) {g} (fee : ∀ n, IsFee (g n))
    (init : ∃ m, ∀ n, g n (b m) ≤ 1) {need : Set B} (count : need.Countable) :
    Nonempty (Exposure b g need) := by
  obtain ⟨o, ho⟩ := init
  rcases need.eq_empty_or_nonempty with e|ne
  · let P : Simons.Problem M B := ⟨b, nn, o, g, fee, ho, _, fun _ => IsFee.const le_rfl⟩
    subst need
    exact ⟨P.exposure _ (fun _ h => h.elim)⟩
  · obtain ⟨a, rfl⟩ := count.exists_eq_range ne
    let P : Simons.Problem M B := ⟨b, nn, o, g, fee, ho, _, fun n => IsFee.proj (a n)⟩
    refine ⟨P.exposure _ ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩

end OAI.NumberTheory.ShaFiniteness.Tensor
