module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Model
import OAI.NumberTheory.RankCircuits.Leaf.Empirical

/-!
# Lane sampler

Choose one short lane list simultaneously sampling continuum-many observables up
to infinitesimals. Each individual test has tiny expected squared error; any finite
set can be passed by some internal sample. Then apply strong saturation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


open Finset Leaf in
open scoped BigOperators in
/-- Variant of Leaf.empirical_var for bounded real observables. -/
private lemma sample_variance (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    {P : Type} [Fintype P] [Nonempty P] (u : P → ℝ) (hu : ∀ p, |u p| ≤ 2) :
    (𝔼 z : I → P, ((𝔼 i, u (z i)) - 𝔼 p, u p)^2) ≤ 16 / Fintype.card I := by
  let m := 𝔼 p, u p
  let f p := u p - m
  have mf : (𝔼 p, f p) = 0 := by rw [expect_sub_distrib,Fintype.expect_const,sub_self]
  have sub (z : I → P) : ((𝔼 i, u (z i)) - 𝔼 p, u p) = 𝔼 i, f (z i) := by
    rw [expect_sub_distrib,Fintype.expect_const]
  simp_rw [sub]
  simp_rw [pow_two,Fintype.expect_mul_expect]
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [expect_comm,Fintype.expect_eq_sum_div_card,sum_eq_single_of_mem i (mem_univ _)]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine expect_le univ_nonempty fun z _ => ?_
    have lo : -2 ≤ m := le_expect univ_nonempty fun p _ => neg_le_of_abs_le (hu p)
    have hi : m ≤ 2 := expect_le univ_nonempty fun p _ => le_of_abs_le (hu p)
    unfold f; nlinarith [(abs_le.mp (hu (z i))).1,(abs_le.mp (hu (z i))).2]
  · intro j _ h
    have ij : Indep (fun z : I → P => z i) (fun z => z j) :=
      (Mutual.pi {i}).of
        (fun _ _ e => congrFun e ⟨i,rfl⟩) (fun _ _ e => congrFun e ⟨j,h⟩)
    rw [ij.expect_mul, (uniform_coordinate (T := fun _ => P) i).expect f, mf, zero_mul]

variable {I P : NSA.Obj.{0}} [HFinite I] [Nonempty I] [HFinite P] [Nonempty P]

@[internal] def mean (u : I ⟶ᵢ fixed ℝ) : ℝˢ :=
  HMeasure.eval (HDist.measure (HDist.unif I)) u

@[internal] def afterSample (u : P ⟶ᵢ fixed ℝ) (z : I ⟶ᵢ P) : I ⟶ᵢ fixed ℝ :=
  ★(u ∘ z)

@[internal] def error (u : P ⟶ᵢ fixed ℝ) : (I ⟶ᵢ P) ⟶ᵢ fixed ℝ :=
  opack (fun z => (mean (afterSample u z) - mean u)^2)

set_option backward.isDefEq.respectTransparency false in
private lemma mean_error [Nonempty (I ⟶ᵢ P)] (u : P ⟶ᵢ fixed ℝ) (h : ∀ p, |u p| ≤ 2) :
    mean (error (I := I) u) ≤ 16 / hcard I := by
  have ni : Nonempty I := inferInstance
  have np : Nonempty P := inferInstance
  standardize with h ni np
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite P
  have e : Fintype.ofFinite (I → P) = (inferInstance : Fintype (I → P)) :=
    Subsingleton.elim _ _
  simp only [FProb.eval_uniform]
  rw [e]
  simpa [Fintype.expect_eq_sum_div_card] using
    sample_variance I u (by simpa using h)

set_option backward.isDefEq.respectTransparency false in
private lemma pass_all (hc : hcard I ≤ tinyHorizon)
    (cost : (ℕ → ℕ) → (I ⟶ᵢ fixed ℝ)) (hc0 : ∀ k i, 0 ≤ cost k i)
    {ε : ℝˢ} (he : 0 < ε) (small : ∀ k, mean (cost k) ≺ ε) :
    ∃ i : I, ∀ k, cost k i ≤ ε := by
  classical
  let q k : IPred I := ★[c := cost k](fun i => c i ≤ ε)
  have win k i : i ∈ q k ↔ cost k i ≤ ε := by unfold q; standardize; rfl
  simp_rw [← win]
  refine strong_sat inferInstance hc q fun a => ?_
  obtain ⟨f,pos,b,tiny⟩ : ∃ f : I ⟶ᵢ fixed ℝ, (∀ i, 0 ≤ f i) ∧
      (∀ k ∈ a, ∀ i, cost k i ≤ f i) ∧ mean f ≺ ε := by
    induction a using Finset.induction_on with
    | empty =>
      let f : I ⟶ᵢ fixed ℝ := ★(fun _ => (0:ℝ))
      refine ⟨f, by unfold f; standardize; simp, by simp, ?_⟩
      have : mean f = 0 := by unfold f; standardize; simp [FProb.eval_uniform]
      trop
    | @insert k a _ ih =>
      obtain ⟨f,pos,b,tiny⟩ := ih
      let g : I ⟶ᵢ fixed ℝ := ★[c := cost k](fun i => f i + c i)
      have e (i) : g i = f i + cost k i := by unfold g; standardize; rfl
      refine ⟨g, fun i => (e i).symm ▸ add_nonneg (pos _) (hc0 _ _), ?_, ?_⟩
      · intro l hl i; rw [e]
        rcases Finset.mem_insert.mp hl with rfl|h
        · exact le_add_of_nonneg_left (pos _)
        · exact (b _ h _).trans (le_add_of_nonneg_right (hc0 _ _))
      · have : mean g = mean f + mean (cost k) := by
          unfold g; standardize; simp [FProb.eval_uniform,Finset.sum_add_distrib,add_div]
        trop [small k]
  have ne : Nonempty I := inferInstance
  obtain ⟨i,hi⟩ : ∃ i, f i ≤ mean f := by
    standardize with ne
    let := Fintype.ofFinite I
    simp [FProb.eval_uniform, ← Fintype.expect_eq_sum_div_card]
    simpa using Finset.exists_le_of_expect_le (f := f) Finset.univ_nonempty le_rfl
  exact ⟨i,fun k hk => (win k i).mpr ((b k hk i).trans (by trop))⟩

instance : Nonempty Samples := by
  have h : Nonempty Path := inferInstance
  standardize with h; infer_instance

variable {G : Scale}

private lemma mean_approx [Testable I] {f : I → G.R} {g : I ⟶ᵢ fixed ℝ}
    (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    mean g =ₐ[G.v] (ravg f).val := by
  rw [mean, ←heval_eq_eval _ g (f := fun i => g i) (by intros; rfl)]
  exact reval_approx _ (by legal) h

set_option backward.isDefEq.respectTransparency false in
lemma sample_stats (f : (ℕ → ℕ) → Path → G.R) (lf : ∀ k, Legal (f k))
    (b : ∀ k i, 0 ≤ f k i ∧ f k i ≤ 1) :
    ∃ z : Samples, ∀ k,
      sts (ravg fun i => f k (z i)) = sts (ravg (f k)) := by
  choose g close using fun k => (lf k).approxRes
  let n : ℝˢ := hcard Keys
  have inf : 0 < n ∧ 1 ≺ n := by
    have big (m : ℕ) : 2^m < n := by
      have := big_keys (2^m+1)
      unfold n; standardize with this
      exact_mod_cast (Nat.succ_le_iff.mp this)
    refine ⟨by trop [big 0], ?_⟩
    rintro ⟨m,h⟩
    exact (big m).not_ge ((le_abs_self _).trans (by simpa using h))
  have err (k) (z : Samples) :
      error (g k) z = (mean (afterSample (g k) z) - mean (g k))^2 := by standardize; rfl
  obtain ⟨z,hz⟩ := pass_all samples_tiny (fun k => error (g k))
    (by intro k z; rw [err]; positivity)
    (show 0 < (hsqrt n)⁻¹ by trop)
    (fun k => by
      have hi := mean_error (I := Keys) (g k) (fun i => by rtrop [b k i,close k i])
      have lo : 0 ≤ mean (error (I := Keys) (g k)) := by
        standardize; simp only [FProb.eval_uniform]; positivity
      unfold n at *; trop)
  refine ⟨z, fun k => ?_⟩
  have c := mean_approx (close k)
  have d := mean_approx (f := fun i => f k (z i)) (g := afterSample (g k) z)
    (fun i => by
      have : afterSample (g k) z i = g k (z i) := by standardize; rfl
      rw [this]; exact close k _)
  have t := hz k; rw [err] at t
  have lo := ravg_mono (f := fun _ => 0) (by legal) (lf k) (fun i => (b k i).1)
  have hi := ravg_mono (h := fun _ => 1) (lf k) (by legal) (fun i => (b k i).2)
  rw [ravg_const] at lo hi
  have st := has_sts (show (ravg (f k)).val ≼ 1 by rtrop)
  change sts (ravg (fun i => f k (z i))).val = sts (ravg (f k)).val
  apply HasSt.sts_eq (K := ℝˢ)
  trop

end OAI.NumberTheory.ShaFiniteness.Pod
