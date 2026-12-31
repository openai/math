module

public import OAI.NumberTheory.Langlands.Rack.Debt.DebtBranch
import OAI.NumberTheory.Langlands.Rack.Maximal
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Coalescing deletions

Reduce debt constructions to one final deletion from a heated family.
Use the branching argument to estimate gap; reduce to constructing the
boiler of heated families.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Rack.Debt

universe u v

section reduction

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} {J : JensenTest Ω} {S : LMS C}

public structure Boiler.Filled (H : Boiler J S) (m : Gens S Ω) : Prop where
  word {A} {x : Ω → S A} : In J S m x → H.has x 0
  heat {A} {x : Ω → S A} : In J S m x → ∀ (ξ : Tits (S A)) {t : ℝ}, 0 ≤ t →
    H.has (fun s ↦ ξ.ray (x s) t)
      (J.source (fun s ↦ t * ξ.busemann 0 (x s)) - t * ξ.busemann 0 (x J.center))

variable {g m : Gens S Ω} {H : Boiler J S} {A B : Row C}

structure Size (y : Ω → S A) (D : ℝ) : Prop where
  rank (i j) : rk (y i) = rk (y j)
  diam (i j) : dist (y i) (y j)^2 ≤ D

lemma Size.mul [S.Pure] {x : Ω → S A} {y : Ω → S B} {D E}
    (hx : Size x D) (hy : Size y E) : Size (fun s ↦ S.mul (x s) (y s)) (D+E) where
  rank i j := by rw [S.rk_mul,S.rk_mul,hx.rank i j,hy.rank i j]
  diam i j := by
    rw [S.dist_mul_sq_of_pure,hx.rank i j]
    linarith [hx.diam i j, hy.diam i j]

def Deleted (H : Boiler J S) (x : Ω → S A) (e D : ℝ) : Prop :=
  ∃ B, ∃ y : Ω → S B, Size y D ∧ H.has (fun s ↦ S.mul (x s) (y s)) e

lemma deleted_zero {x : Ω → S A} {e} (hx : H.has x e) : Deleted H x e 0 := by
  refine ⟨1,fun _ ↦ 0,⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩,?_⟩
  simpa only [add_zero] using H.mul hx (H.const (0 : S 1))

lemma reduce [S.Pure] (le : g ≤ m) (j : Maximal (Joint J S) m) (f : H.Filled m)
    {x : Ω → S A} {b D} (h : Debt J S g x b D) :
    HasBound b ∧ Deleted H x (J.source b - b J.center) D := by
  induction h with
  | mark h =>
    simp only [map_zero,Pi.zero_apply,sub_zero]
    exact ⟨HasBound.const _,deleted_zero (f.word (.var (h le j)))⟩
  | @heat A x h ξ t ht =>
    refine ⟨?_,deleted_zero (f.heat (.var (h le j)) ξ ht)⟩
    apply HasBound.const_mul
    refine (((HasBound.const 0).dist (j.1.bounded (h le j))).mul_const (dist ξ 0)).mono_norm ?_
    exact fun s ↦ ξ.abs_busemann 0 (x s)
  | act _ e ih =>
    obtain ⟨b,B,y,size,h⟩ := ih
    refine ⟨b,B,y,size,?_⟩
    simpa only [S.act_mul,S.act_refl] using H.act h (.mul e (.refl B))
  | @mul A B _ _ b c _ _ _ _ ih kh =>
    obtain ⟨bb,P,y,sy,hy⟩ := ih
    obtain ⟨bc,Q,z,sz,hz⟩ := kh
    obtain ⟨e,he⟩ := exchange S A P B Q
    rw [map_add,Pi.add_apply,add_sub_add_comm]
    refine ⟨bb.add bc,P*Q,_,sy.mul sz,?_⟩
    simpa only [he] using H.act (H.mul hy hz) e
  | erase _ r d ih =>
    obtain ⟨b,P,z,size,h⟩ := ih
    rw [add_comm]
    refine ⟨b,_,_,Size.mul ⟨r,d⟩ size,?_⟩
    simpa only [S.act_mulAssoc] using H.act h (.mulAssoc ..)
  | change _ bc e ih =>
    rw [← e]
    exact ⟨bc,ih.2⟩
  | mono _ l ih =>
    obtain ⟨b,B,y,s,h⟩ := ih
    exact ⟨b,B,y,⟨s.rank,fun i j ↦ (s.diam i j).trans l⟩,h⟩
  | shift _ hh ih =>
    obtain ⟨b,B,y,size,h⟩ := ih
    have k := H.mul (f.word (.shift hh (.const (0 : S 1)))) h
    refine ⟨b,B,y,size,?_⟩
    simpa only [S.shift_mul,S.act_shift,S.act_oneMul,zero_add] using H.act k (.oneMul _)

end reduction

lemma choose_fee {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e a b : ℝ, 0 ≤ e →
      (∀ n : ℕ, n*(a-b) ≤ √(n*D) + 2^n * √(2*(n*e))) → a ≤ b + ε + K * e := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (D / (ε/2)^2) 1)
  obtain ⟨hn,h1⟩ := max_lt_iff.mp hn
  have h0 : 0 < (n:ℝ) := lt_trans zero_lt_one h1
  refine ⟨(2^n)^2 / ε, by positivity, fun e a b he h ↦ ?_⟩
  have hD : √(n*D) ≤ n*(ε/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp hn).le h0.le
    linarith only [this]
  apply (mul_le_mul_iff_right₀ (mul_pos h0 hε)).mp
  have hd : (2^n)^2 / ε * ε = ((2:ℝ)^n)^2 := div_mul_cancel₀ _ hε.ne'
  have hs := Real.sq_sqrt (show 0 ≤ 2*(n*e) by positivity)
  have hx := mul_le_mul_of_nonneg_left ((h n).trans (add_le_add hD le_rfl)) hε.le
  linear_combination hx + (sq_nonneg (ε - 2^n * √(2*(n*e)))) / 2 +
    ((2:ℝ)^n)^2 / 2 * hs - n*e * hd + ε^2 / 2 * h1

public theorem of_filled
    (fill : ∀ {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {J : JensenTest Ω}
      {S : LMS C} [S.Pure] {m : Gens S Ω}, Joint J S m → ∃ H : Boiler J S, H.Filled m) :
    DebtAPI.{u,v} where
  result hε D := by
    obtain ⟨K,hK,useK⟩ := choose_fee hε D
    refine ⟨K,hK,?_⟩
    intro C _ _ Ω J S _ g j A x b h
    obtain ⟨m,le,hm⟩ := j.exists_max
    obtain ⟨H,f⟩ := fill hm.1
    obtain ⟨bb,B,y,sy,h⟩ := reduce le hm f h
    obtain ⟨bx,rx,k⟩ := H.estimate h sy.rank sy.diam
    have e := H.nonneg h
    exact ⟨bx,bb,rx,sub_nonneg.mp e,fun z ↦ useK _ _ _ e (k z)⟩

end OAI.NumberTheory.Langlands.Rack.Debt
