module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Draw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.FiniteTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.FiniteProbability
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Likely filter
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Finset Filter Function Topology
open scoped NNReal BigOperators

variable {T J K : Type} [AddCommGroup T] [Fintype J] [DecidableEq J]

def toss {s : Finset T} (σ : J → batch s) (j : J) : T := σ j

omit [Fintype J] in
lemma toss_update {s : Finset T} (σ : J → batch s) (j : J) (y : batch s) :
    toss (update σ j y) = set (toss σ) j y := by
  ext k
  by_cases h : k = j <;> simp [h, toss]

variable [Fact (IsAddTorsion T)]

def Usual (P : (J → T) → Prop) : Prop :=
  Tendsto (fun s : Finset T ↦ fail (fun σ : J → batch s ↦ P (toss σ))) atTop (𝓝 0)

lemma Usual.imp {P Q : (J → T) → Prop} (h : Usual P) (f : ∀ x, P x → Q x) : Usual Q :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ expect_nonneg fun _ _ ↦ bad_nn _) (fun _ ↦ fail_imp fun _ ↦ f _)

lemma Usual.all (u : Finset K) (P : K → (J → T) → Prop) (h : ∀ k ∈ u, Usual (P k)) :
    Usual (fun x ↦ ∀ k ∈ u, P k x) := by
  unfold Usual at *
  have t := tendsto_finsetSum u h
  rw [sum_const_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ ↦ expect_nonneg fun _ _ ↦ bad_nn _) (fun s ↦
      fail_all u fun k (σ : J → batch s) ↦ P k (toss σ))

lemma usual_wall [Infinite T] (w : Wall J T) : Usual (fun x ↦ ¬w.bad x) := by
  classical
  obtain ⟨j, c, h⟩ := w.sparse
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (c : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp batch_large))
    (fun _ ↦ expect_nonneg fun _ _ ↦ bad_nn _) ?_
  intro s
  simp only [Function.comp_apply, fail]
  rw [← integrate j]
  refine expect_le univ_nonempty fun σ _ ↦ ?_
  simp only [toss_update, bad, ite_not, Fintype.expect_eq_sum_div_card, sum_boole]
  gcongr
  let u := univ.filter fun y : batch s ↦ w.bad (set (toss σ) j y)
  change u.card ≤ _
  rw [← card_map (f := Function.Embedding.subtype _) (s:=u)]
  refine h (toss σ) _ fun t ht ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_map.mp ht
  exact (mem_filter.mp hy).2

lemma usual_inj [Infinite T] : Usual (fun x : J → T ↦ Injective x) := by
  refine (Usual.all ((univ : Finset J).offDiag) (fun e x ↦ x e.1 ≠ x e.2) ?_).imp ?_
  · rintro ⟨i, j⟩ hij
    have h : i ≠ j := (mem_offDiag.mp hij).2.2
    exact usual_wall ⟨(fun x ↦ x i = x j), j, 1, fun x S hx ↦
      card_le_one.mpr fun a ha b hb ↦ by
        have ea : x i = a := by simpa [h] using hx a ha
        have eb : x i = b := by simpa [h] using hx b hb
        exact ea.symm.trans eb⟩
  · exact fun x hx i j e ↦ of_not_not fun n ↦ hx (i, j) (by simp [n]) e


lemma shifts_bound (P : (J → T) → Prop) (S : Finset (J → T)) :
    ∀ᶠ s in atTop, fail (fun σ : J → batch s ↦ ∀ v ∈ S, P (toss σ + v)) ≤
      (S.card : ℝ) * fail (fun σ : J → batch s ↦ P (toss σ)) := by
  have h : ∀ᶠ s in atTop, ∀ v ∈ S, ∀ j, v j ∈ batch s := by
    rw [eventually_all_finset]
    exact fun _ _ ↦ eventually_all.mpr fun _ ↦ eventually_batch _
  filter_upwards [h] with s hs
  refine (fail_all S (fun v σ ↦ P (toss σ + v))).trans_eq ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv ↦ ?_
  let u (j : J) : batch s := ⟨v j, hs v hv j⟩
  unfold fail
  exact Fintype.expect_equiv (Equiv.addRight u) _ _ fun _ ↦ rfl


variable {ι : Type} [Fintype ι] [DecidableEq ι] {θ : ι → ℝ≥0}

/-- An event holds with super-polynomial likelihood. -/
def Likely (P : Draw T θ → Prop) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ s in atTop,
    (n : ℝ)^k * fail (fun σ : Charge θ n → batch s ↦ P ⟨n, toss σ⟩) ≤ 1

lemma Likely.imp {P Q : Draw T θ → Prop} (h : Likely P) (f : ∀ d, P d → Q d) :
    Likely Q := fun k ↦ (h k).mono fun _ hn ↦ hn.mono fun _ hs ↦
  (mul_le_mul_of_nonneg_left (fail_imp fun _ ↦ f _) (by positivity)).trans hs

lemma Likely.and {P Q : Draw T θ → Prop} (h : Likely P) (h' : Likely Q) :
    Likely (fun d ↦ P d ∧ Q d) := by
  intro k
  filter_upwards [h (k + 1), h' (k + 1), eventually_ge_atTop 2] with n hp hq h2
  filter_upwards [hp, hq] with s hs hs'
  refine (mul_le_mul_of_nonneg_left
    (fail_and (fun σ ↦ P ⟨_, toss σ⟩) (fun σ ↦ Q ⟨_, toss σ⟩)) (by positivity)).trans ?_
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by linarith)
  rw [pow_succ] at hs hs'
  linarith

lemma likely_usual {P : Draw T θ → Prop}
    (h : ∀ᶠ n in atTop, Usual (fun x ↦ P ⟨n, x⟩)) : Likely P := by
  intro k
  filter_upwards [h] with n hn
  unfold Usual at hn
  exact (hn.const_mul ((n : ℝ)^k)).eventually (ge_mem_nhds (by rw [mul_zero]; exact zero_lt_one))

lemma likely_n {p : ℕ → Prop} :
    Likely (fun d : Draw T θ ↦ p d.n) ↔ ∀ᶠ n in atTop, p n := by
  constructor
  · intro h
    filter_upwards [h 1, eventually_ge_atTop 2] with n hn h2
    obtain ⟨s, hs⟩ := hn.exists
    by_contra hh
    simp [fail, bad_false hh] at hs
    linarith
  · intro h k
    filter_upwards [h] with n hn
    refine Eventually.of_forall fun s ↦ ?_
    simp [fail, bad_true hn]

variable (T θ) in
def likely : Filter (Draw T θ) where
  sets := {S | Likely (· ∈ S)}
  univ_sets := likely_n (p:=fun _ ↦ True) |>.mpr (.of_forall fun _ ↦ trivial)
  sets_of_superset h f := Likely.imp h f
  inter_sets h h' := Likely.and h h'

lemma likely_map : (likely T θ).map Draw.n = atTop := Filter.ext fun _ ↦ likely_n

lemma likely_atTop : Tendsto Draw.n (likely T θ) atTop := likely_map.le

lemma likely_inj [Infinite T] :
    ∀ᶠ d : Draw T θ in likely T θ, Injective d.pos :=
  likely_usual (.of_forall fun _ ↦ usual_inj)

lemma likely_avoids [Infinite T] (W : (n : ℕ) → Finset (Wall (Charge θ n) T)) :
    ∀ᶠ d : Draw T θ in likely T θ, ∀ w ∈ W d.n, ¬w.bad d.pos :=
  likely_usual (P:=fun d : Draw T θ ↦ ∀ w ∈ W d.n, ¬w.bad d.pos)
    (.of_forall fun n ↦ Usual.all (W n) (fun w x ↦ ¬w.bad x) fun w _ ↦ usual_wall w)


lemma likely_shifts (S : (n : ℕ) → Finset (Charge θ n → T))
    (hS : ∃ k : ℕ, ∀ᶠ n in atTop, (S n).card ≤ n ^ k)
    {P : Draw T θ → Prop} (hP : ∀ᶠ d : Draw T θ in likely T θ, P d) :
    ∀ᶠ d : Draw T θ in likely T θ, ∀ v ∈ S d.n, P ⟨d.n, d.pos + v⟩ := by
  obtain ⟨k, hk⟩ := hS
  change Likely P at hP
  change Likely (fun d : Draw T θ ↦ ∀ v ∈ S d.n, P ⟨d.n, d.pos + v⟩)
  intro m
  filter_upwards [hP (m + k), hk] with n hp hc
  filter_upwards [hp, shifts_bound (fun x ↦ P ⟨n, x⟩) (S n)] with s hs hb
  rw [pow_add, mul_assoc] at hs
  exact (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (expect_nonneg fun _ _ ↦ bad_nn _))) (by positivity)).trans hs
