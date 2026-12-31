module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Numerical propagation for the depth stencil

We measure excess values on a grid of independent precisions. The star argument supplies a
separate recurrence on infima, which quickly bounds them by a multiple of the initial bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

private lemma slice (f : ℕ → ℝ) (low : 0 ≤ f 1) (ok : 0 ≤ f 2)
    (step : ∀ k, f (k+1) + 2*f (k+3) ≤ 3*f (k+2)) :
    ∀ N, 2 ≤ N → f N ≤ 2*f 2 := by
  suffices aux : ∀ k, 2*f (k+2)-f (k+1) ≤ 2*f 2 ∧ f (k+2) ≤ 2*f 2 from by
    intro N hN
    simpa only [Nat.sub_add_cancel hN] using (aux (N-2)).2
  intro k
  induction k with
  | zero => constructor <;> simp <;> linarith
  | succ k ih =>
    constructor <;> linarith [step k]

variable {I : Type}

structure Row (i : I) (a b c : I → ℕ) : Prop where
  span : a i + 1 = b i
  next : b i + 1 = c i
  pos : 1 ≤ a i
  fix (j) : j ≠ i → a j = b j ∧ c j = b j

theorem sweep [Fintype I] (f : (I → ℕ) → ℝ) (low : ∀ k, 0 ≤ f k)
    (step : ∀ i a b c, Row i a b c → f a + 2*f c ≤ 3*f b)
    (N : ℕ) (hN : 2 ≤ N) :
    f (fun _ => N) ≤ 2 ^ Fintype.card I * f (fun _ => 2) := by
  classical
  let box (s : Finset I) (j) := if j ∈ s then N else 2
  suffices aux : ∀ s, f (box s) ≤ 2 ^ s.card * f (fun _ => 2) from by
    simpa [box] using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [box]
  | @insert i s hi ih =>
    let g (k : ℕ) (j) := if j = i then k else box s j
    have row (k) : Row i (g (k+1)) (g (k+2)) (g (k+3)) := by
      constructor
      · simp [g]
      · simp [g]
      · simp [g]
      · intro j hj
        simp [g, hj]
    have e2 : g 2 = box s := by
      funext j
      by_cases h : j = i <;> simp [g, box, h, hi]

    have eN : g N = box (insert i s) := by
      funext j
      by_cases h : j = i <;> simp [g,box,h]
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc, ← eN]
    have u := slice (fun k => f (g k)) (low _) (low _)
      (fun k => step i _ _ _ (row k)) N hN
    change f (g N) ≤ 2*f (g 2) at u
    rw [e2] at u
    exact u.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

structure Basket (I : Type) where
  crop : (I → ℕ) → Set ℝ
  alive k : (crop k).Nonempty
  low k : 0 ∈ lowerBounds (crop k)
  step (i) (a b c : I → ℕ) : Row i a b c →
    ∀ x ∈ lowerBounds (crop a), ∀ z ∈ lowerBounds (crop c),
      ∀ y ∈ crop b, x + 2*z ≤ 3*y

namespace Basket
variable (p : Basket I)

def cut (k) := sInf (p.crop k)

lemma bound (k) : IsGLB (p.crop k) (p.cut k) :=
  isGLB_csInf (p.alive k) ⟨_,p.low k⟩

lemma cheap [Fintype I] (N : ℕ) (hN : 2 ≤ N) :
    p.cut (fun _ => N) ≤ 2^Fintype.card I * p.cut (fun _ => 2) := by
  refine sweep _ (fun k => (p.bound k).2 (p.low k)) ?_ N hN
  intro i a b c h
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 3)]
  apply (p.bound b).2
  intro y hy
  exact (div_le_iff₀' (by norm_num)).mpr (p.step i a b c h _ (p.bound a).1 _ (p.bound c).1 y hy)

lemma clash [Fintype I] {C r P ε δ : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hr : 0 < r) (hrP : r ≤ P)
    (hN : 2 ≤ N) (big : 2^Fintype.card I * (C*3) < ε * N / 6)
    (hδ : N * P ≤ δ)
    (enter : ∀ q ∈ lowerBounds (p.crop (fun _ => 2)),
      q*r ≤ C*r*(2*P+r))
    (finish : ∀ z ∈ p.crop (fun _ => N), ε*δ*(N*P/2) ≤ z*(3*δ)) : False := by
  have P0 := hr.trans_le hrP
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have lo : ε * N / 6 * P ≤ p.cut (fun _ => N) := by
    apply (p.bound _).2
    intro z hz
    apply le_of_mul_le_mul_right _ (show 0 < 3 * δ by positivity)
    rw [show ε * N / 6 * P * (3 * δ) = ε*δ*(N*P/2) by ring]
    exact finish z hz
  have hi : p.cut (fun _ => 2) ≤ C*3*P := by
    apply le_of_mul_le_mul_right _ hr
    refine (enter _ (p.bound _).1).trans ?_
    calc
      _ ≤ C*r*(2*P+P) := by gcongr
      _ = C*3*P*r := by ring
  apply big.not_ge
  apply le_of_mul_le_mul_right _ P0
  apply (lo.trans (p.cheap N hN)).trans
  rw [mul_assoc]
  gcongr

end Basket

lemma choose_capacity (d : ℕ) (C ε : ℝ) (h : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ 2^d * (C*3) < ε * N / 6 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2^d * (C*3) * 6 / ε)
  refine ⟨max N 2, le_max_right .., (lt_div_iff₀ (by norm_num)).mpr ?_⟩
  exact (div_lt_iff₀' h).mp (hN.trans_le (by exact_mod_cast le_max_left _ _))

lemma choose_small {P B L M : ℝ} (hP : 0 < P) (hB : 0 < B) :
    ∃ (k : ℕ) (r : ℝ), k ≠ 0 ∧ r = P / k ∧ 0 < r ∧ r ≤ P ∧ L*r ≤ B ∧ M*r < 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (L*P/B) (M*P)) 1)
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (max_lt_iff.mp hk).imp_left max_lt_iff.mp
  have kp : 0 < (k : ℝ) := zero_lt_one.trans h₃
  refine ⟨k, P/k, by exact_mod_cast kp.ne', rfl, by positivity,
    div_le_self hP.le h₃.le, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ kp, ← div_le_iff₀' hB]
    exact h₁.le
  · rwa [← mul_div_assoc, div_lt_one kp]

lemma choose_high {P δ : ℝ} (hP : 0 < P) (h : P ≤ δ) :
    ∃ m : ℕ, δ ≤ m * P ∧ m * P ≤ 2 * δ := by
  let m := ⌈δ/P⌉₊
  have h₁ : δ/P ≤ m := Nat.le_ceil _
  have h₂ : (m:ℝ) < δ/P + 1 := Nat.ceil_lt_add_one (div_nonneg (hP.le.trans h) hP.le)
  refine ⟨m, (div_le_iff₀ hP).mp h₁, ?_⟩
  calc
    _ ≤ (δ/P + 1)*P := by gcongr
    _ ≤ _ := by rw [add_mul, div_mul_cancel₀ _ hP.ne']; linarith

lemma entering {B u H D δ r q L M s e : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hH : H ≤ B) (hM : 0 ≤ M) (loss : δ = D - M*r) (he : e ≤ B*(L*r))
    (low : u ≤ H*D+r)
    (chord : H*δ*s + (H*δ+q)*r ≤ (u+2*e)*(s+r)) :
    q*r ≤ (B*M+1+2*B*L)*r*(s+r) := by
  calc
    _ ≤ (u+2*e-H*δ)*(s+r) := by linarith
    _ ≤ _ := by
      gcongr
      rw [loss]
      have : H*(M*r) ≤ B*(M*r) := by gcongr
      linarith

lemma finishing {u H δ ε s a : ℝ} (hs : s ≤ 2*δ) (ha : a ≤ δ)
    (floor : H*δ ≤ u)
    (chord : H*δ*s + (H*δ+ε*δ)*a ≤ u*(s+a)) :
    ε*δ*a ≤ (u-H*δ)*(3*δ) := by
  calc
    _ ≤ (u-H*δ)*(s+a) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr floor)

lemma cheap_point {D y r : ℝ} (hD : 0 < D) (hr : 0 < r)
    {X : Type} {A : Set X} {u : X → ℝ} (floor : ∀ x ∈ A, 0 ≤ u x)
    (miss : ¬ ∀ x ∈ A, y*D ≤ u x) :
    ∃ H ≤ y, (∀ x ∈ A, H*D ≤ u x) ∧ ∃ x ∈ A, u x ≤ H*D+r := by
  push Not at miss
  obtain ⟨w,hw,cheap⟩ := miss
  have glb : IsGLB (u '' A) (sInf (u '' A)) :=
    isGLB_csInf (Set.Nonempty.image _ ⟨_,hw⟩) ⟨0, Set.forall_mem_image.mpr floor⟩
  have lo := glb.1 (Set.mem_image_of_mem _ hw)
  refine ⟨_, (div_le_iff₀ hD).mpr (lo.trans cheap.le), ?_⟩
  rw [div_mul_cancel₀ _ hD.ne']
  refine ⟨fun _ hw => glb.1 (Set.mem_image_of_mem _ hw), ?_⟩
  obtain ⟨_, ⟨x,hx,rfl⟩, lt⟩ := glb.exists_between (lt_add_of_pos_right _ hr)
  exact ⟨x,hx,lt.2.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
