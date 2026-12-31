module

public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.Rack.Transfer
import OAI.NumberTheory.Langlands.Rack.Dilute
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Removing a centered spectator

Old positive expressions satisfy rank subharmonicity by transfer.
The compiler of `Dilute` thus gives rank subharmonicity up to
an error depending on the high and low envelopes; for a bounded
centered spectator their norms are only O(√cost). Tensor powers
eliminate the error, as cost grows at most linearly.
Conclude joint extension by **any** finite cost expressions
with rank harmonicity, in particular after deleting the spectator.

Proof of `DeleteAPI` given transfer and an orthogonality API.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Rack.Dilute

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v}
  {J : JensenTest Ω} {S : LMS C} {g : Gens S Ω} {A B D : Row C}

/-- Orthogonality property we need of centered points. -/
public structure Orth (S : LMS C) : Prop where
  zero {A : Row C} {x : S A} : S.Centered x → rk x = 0
  add {A B : Row C} {x : S A} : S.Centered x → ∀ y : S B,
    dist (S.mul x y) 0 ^ 2 ≤ dist x 0 ^ 2 + dist y 0 ^ 2

open BTMetric

lemma envelopes (o : Orth S) {p : S B} (hp : S.Centered p) {L : ℝ}
    (h : dist p 0 ≤ L) (n : ℕ) :
    -√(n * L^2) ≤ rk (low p n) ∧ rk (high p n) ≤ √(n * L^2) := by
  have aux {D} (q : S D) : |rk q| ≤ dist q 0 := by
    simpa using abs_rk_sub_le_dist q 0
  suffices dist (low p n) 0 ^ 2 ≤ n * L^2 ∧ dist (high p n) 0 ^ 2 ≤ n * L^2 from
    ⟨(abs_le.mp ((aux _).trans (Real.le_sqrt_of_sq_le this.1))).1,
     (abs_le.mp ((aux _).trans (Real.le_sqrt_of_sq_le this.2))).2⟩
  induction n with
  | zero => simp [low, high]
  | succ n ih =>
    have step {q : S (tape B n)} (hq : dist q 0 ^ 2 ≤ n * L^2) :
        dist (S.mul p q) 0 ^ 2 ≤ (n.succ : ℝ) * L^2 := by
      rw [Nat.cast_succ,add_mul, one_mul, add_comm]
      exact (o.add hp q).trans (add_le_add (pow_le_pow_left₀ dist_nonneg h _) hq)
    constructor
    · refine (pow_le_pow_left₀ dist_nonneg ?_ _).trans (step ih.1)
      simpa only [inf_idem] using! dist_inf_right_le (S.mul p (low p n)) 0 0
    · refine (pow_le_pow_left₀ dist_nonneg ?_ _).trans (step ih.2)
      simpa only [sup_idem] using! dist_sup_right_le (S.mul p (high p n)) 0 0

variable {x : Ω → S A}

def defect (J : JensenTest Ω) (x : Ω → S A) : ℝ :=
  rk (x J.center) - J.source (fun s ↦ rk (x s))

lemma Old.bound (hx : Old J g x) (j : Joint J S g) : HasBound x := by
  induction hx with
  | word w => exact j.bounded_word w
  | sup _ _ i k => exact i.btSup k

section

variable [TransferWorks.{u, v}]

lemma Old.rk_le (hx : Old J g x) (j : Joint J S g) :
    rk (x J.center) ≤ J.source (fun s ↦ rk (x s)) := by
  obtain ⟨T,hT⟩ := TransferWorks.result j A
  rw [← T.rank (hx.bound j)]
  apply rk_mono
  suffices ∀ v, HasBound v → (∀ s, x s ≤ v s) → x J.center ≤ T v from
    this _ (hx.bound j) (fun _ ↦ le_rfl)
  induction hx with
  | word w =>
    intro v b h
    rw [← hT w, ← gap_eq_zero]
    refine le_antisymm ((T.gap_le (j.bounded_word w) b).trans ?_) (gap_nonneg ..)
    simp only [gap_eq_zero.mpr (h _),Mean.const,le_refl]
  | sup _ _ i k =>
    intro v b h
    exact sup_le (i v b fun s ↦ le_sup_left.trans (h s))
      (k v b fun s ↦ le_sup_right.trans (h s))

variable {y : Ω → S B} {n : ℕ}

lemma estimate (o : Orth S) (j : Joint J S g) (hy : ∀ s, S.Centered (y s))
    {L : ℝ} (h : ∀ s, dist (y s) 0 ≤ L)
    (hx : Cost J g y n x) (bx : HasBound x) :
    defect J x ≤ 2 * √(n * L^2) := by
  obtain ⟨z,w,l,r⟩ := hx.covered n le_rfl
  have e := J.source.mono (w.bound j).btRank (bx.btRank.add (HasBound.const √(n * L^2))) (fun s ↦
    calc
      rk (z s) ≤ _ := rk_mono (r s)
      _ ≤ _ := by
        rw [S.rk_mul]
        exact add_le_add le_rfl (envelopes o (hy s) (h s) n).2)
  rw [Mean.add, Mean.const] at e
  have a := (rk_mono (l J.center)).trans ((w.rk_le j).trans e)
  rw [S.rk_mul] at a
  unfold defect
  linear_combination a + (envelopes o (hy J.center) (h J.center) n).1

end

variable {y : Ω → S B} {n : ℕ}

lemma amplify (hx : Cost J g y n x) (bx : HasBound x) (k : ℕ) :
    ∃ D, ∃ z : Ω → S D, Cost J g y (k*n) z ∧ HasBound z ∧ defect J z = k * defect J x := by
  induction k with
  | zero =>
    rw [zero_mul]
    exact ⟨A,_, Cost.word (.const 0), .const 0, by simp [defect]⟩
  | succ k ih =>
    obtain ⟨D,z,h,b,r⟩ := ih
    rw [Nat.succ_mul]
    refine ⟨_,_, h.mul hx, b.lmsMul bx, ?_⟩
    rw [Nat.cast_succ, add_mul, ← r]
    simp only [defect,S.rk_mul,Mean.add,one_mul]
    ring

lemma shrink (d a : ℝ) (ha : 0 ≤ a) (h : ∀ k : ℕ, k*d ≤ 2 * √(k*a)) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨k,hk⟩ := exists_nat_gt (4*a / d^2)
  have pk : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have h₁ := pow_le_pow_left₀ (by positivity) (h k) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at hk
  have h₂ := mul_lt_mul_of_pos_left hk pk
  linarith

lemma rank_cost [TransferWorks.{u, v}] (o : Orth S) (j : Joint J S g)
    (hy : ∀ s, S.Centered (y s)) (by' : HasBound y) (hx : Cost J g y n x) (bx : HasBound x) :
    rk (x J.center) ≤ J.source (fun s ↦ rk (x s)) := by
  obtain ⟨L,b⟩ := by'.dist_le 0
  apply sub_nonpos.mp
  change defect J x ≤ 0
  apply shrink _ (n * L^2) (by positivity)
  intro k
  obtain ⟨D,z,hz,bz,r⟩ := amplify hx bx k
  simpa only [r,Nat.cast_mul,mul_assoc] using estimate o j hy b hz bz


def extension (J : JensenTest Ω) (g : Gens S Ω) (y : Ω → S B) : Gens S Ω :=
  fun _ ↦ {x | HasBound x ∧ J.source (fun s ↦ rk (x s)) = rk (x J.center) ∧ ∃ n, Cost J g y n x}

lemma compile (hx : In J S (extension J g y) x) : ∃ n, Cost J g y n x := by
  induction hx with
  | var h => exact h.2.2
  | const _ => exact ⟨_,.word (.const _)⟩
  | act _ _ i => exact ⟨_, i.choose_spec.act _⟩
  | sum _ _ _ i k => exact ⟨_, i.choose_spec.sum k.choose_spec _⟩
  | mul _ _ i k => exact ⟨_, i.choose_spec.mul k.choose_spec⟩
  | shift h _ i => exact ⟨_, i.choose_spec.shift h⟩

lemma joint [TransferWorks.{u, v}] (o : Orth S) (j : Joint J S g)
    (hy : ∀ s, S.Centered (y s)) (by' : HasBound y) :
    Joint J S (extension J g y) where
  bounded h := h.1
  rank h := h.2.1
  test w z := by
    obtain ⟨n,hw⟩ := compile w
    simp only [gap_eq, Mean.sub, Mean.const]
    exact sub_le_sub (rank_cost o j hy by' (hw.sup (.word (.const z)))
      ((In.hasBound w (fun h ↦ h.1)).btSup (.const _))) le_rfl

public theorem provesDelete [TransferWorks.{u, v}]
    (o : ∀ {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C), Orth S) : DeleteAPI.{u, v} where
  left {C} _ _ {Ω J S g} hg {A B x y} w by' hy := by
    have inc : g ≤ extension J g y :=
      fun _ _ h ↦ ⟨hg.1.bounded h, hg.1.rank h, _, Cost.word (.var h)⟩
    apply hg.2 (joint (o S) hg.1 hy by') inc A
    refine ⟨?_, ?_, _, cost_one (.var w)⟩
    · -- boundedness via distance to (0 ⊗ y)
      apply (HasBound.const 0).of_dist
      exact ((hg.1.bounded w).dist ((HasBound.const 0).lmsMul by')).congr
        (fun s ↦ S.dist_mul_left (x s) 0 (y s))
    · simpa only [S.rk_mul,(o S).zero (hy _),add_zero] using hg.1.rank w

end OAI.NumberTheory.Langlands.Rack.Dilute
