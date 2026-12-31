module

public import Mathlib.Topology.MetricSpace.Basic
import OAI.NumberTheory.Langlands.CAT0Basic

public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.EN.Splice
public import OAI.NumberTheory.Langlands.RateAtlas

import OAI.NumberTheory.Langlands.RateJoin
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# States at all rates

Trajectory construction concomitant with physical refinement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.RateAtlas

open EN Lab

variable {K : LabelKit} (R : RateAtlas K) {G : Geo K}
variable {a b w : PosReal} {A B : Lab finiteKit}

@[expose] public def joinState (h : a + b = w) (x : State (G.pull (R a)) A)
    (y : State (G.pull (R b)) A) : State (G.pull (R w)) A :=
  show State G (R w A) from push (R.join h A) (repeated x ⊗ₑ repeated y)

public lemma repeated_joinState (h : a + b = w) (x : State (G.pull (R a)) A)
    (y : State (G.pull (R b)) A) :
    repeated (R.joinState h x y) = push (R.join h A) (repeated x ⊗ₑ repeated y) := rfl

public lemma dist_joinState_sq (h : a + b = w) (x x' : State (G.pull (R a)) A)
    (y y' : State (G.pull (R b)) A) :
    dist (R.joinState h x y) (R.joinState h x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [← dist_repeated, repeated_joinState, repeated_joinState, dist_push,
    dist_tens_sq, dist_repeated, dist_repeated]

@[simp]
public lemma joinState_zero (h : a + b = w) (A) : R.joinState (G := G) (A := A) h 0 0 = 0 :=
  repeated_inj (by simp [repeated_joinState])

public lemma joinState_push (h : a + b = w) (e : Gate A B) (x : State (G.pull (R a)) A)
    (y : State (G.pull (R b)) A) :
    R.joinState h (push e x) (push e y) = push e (R.joinState h x y) := by
  apply repeated_inj
  rw [repeated_joinState, repeated_push, repeated_push, repeated_push, repeated_joinState,
    ← push_prod, ← push_trans, ← push_trans]
  exact congrArg (fun e => push e _) (Gate.ext fun x => (R.gate_join h e x).symm)

public lemma joinState_warm (h : a + b = w) (x : State (G.pull (R a)) A)
    (y : State (G.pull (R b)) A) (t : ℝ) :
    R.joinState h (warm x t) (warm y t) = warm (R.joinState h x y) t := by
  apply repeated_inj
  rw [repeated_joinState, repeated_warm, repeated_warm, repeated_warm, repeated_joinState,
    ← warm_tens, push_warm]

private def box {K' : LabelKit} {F : KitFun K' K} {A B : Lab K'}
    (x : State (G.pull F) (A.prod B)) :=
  push (F.mul A B).symm (repeated x)

private lemma box_join (h : a + b = w)
    (x : State (G.pull (R a)) (A.prod B)) (y : State (G.pull (R b)) (A.prod B)) :
    box (R.joinState h x y) = push ((R.join h A).prod (R.join h B))
      (push (.shuffle _ _ _ _) (box x ⊗ₑ box y)) := by
  simp only [box, repeated_joinState, ← push_prod, ← push_trans]
  exact congrArg (fun e => push e _) (Gate.ext fun x => R.symm_mul_join h _ _ x)

public lemma joinState_tens (h : a + b = w)
    (x : State (G.pull (R a)) A) (x' : State (G.pull (R a)) B)
    (y : State (G.pull (R b)) A) (y' : State (G.pull (R b)) B) :
    R.joinState h (x ⊗ₑ x') (y ⊗ₑ y') =
      R.joinState h x y ⊗ₑ R.joinState h x' y' := by
  apply repeated_inj
  apply push_injective ((R w).mul A B).symm
  rw [← box, box_join]
  simp only [box, repeated_tens, repeated_joinState, push_symm_push, push_shuffle, push_prod]

private lemma split_box {K' : LabelKit} {F : KitFun K' K} {A B : Lab K'}
    (x : State (G.pull F) (A.prod B)) :
    split (box x) = (repeated (split x).1, repeated (split x).2) := by
  rw [box]
  apply split_eq_of_min
  intro a b
  rw [← dist_push (F.mul A B), ← dist_push (F.mul A B) _ (a ⊗ₑ b), push_push_symm]
  exact splitProj_min (x := x) a b

public lemma split_joinState [Split G] (h : a + b = w)
    (x : State (G.pull (R a)) (A.prod B)) (y : State (G.pull (R b)) (A.prod B)) :
    split (R.joinState h x y) =
      (R.joinState h (split x).1 (split y).1, R.joinState h (split x).2 (split y).2) := by
  have e := split_box (R.joinState h x y)
  rw [box_join, split_push_prod, Split.grouped, split_box, split_box] at e
  exact e.symm

@[expose] public def splice (G : Geo K) [Split G] (h : a + b = w) :
    Splice (G.pull (R a)) (G.pull (R b)) (G.pull (R w)) where
  join := R.joinState h
  dist_join := R.dist_joinState_sq h
  join_zero := R.joinState_zero h
  join_push := R.joinState_push h
  join_tens := R.joinState_tens h
  join_warm t x y := R.joinState_warm h x y t
  split_join := R.split_joinState h

open _root_.Filter Topology

public lemma _root_.OAI.NumberTheory.Langlands.PosReal.additive (f : PosReal → ℝ) (add : ∀ a b, f (a + b) = f a + f b)
    (nn : ∀ a, 0 ≤ f a) (x : PosReal) : f x = x * f 1 := by
  have mul {a b : PosReal} {k : ℕ} (h : RateCopies k a b) : f b = k * f a := by
    induction h with
    | one => simp
    | step h g ih => rw [← g, add, ih, Nat.cast_add, Nat.cast_one]; ring
  have mono {a b : PosReal} (h : (a : ℝ) < b) : f a ≤ f b := by
    let c : PosReal := ⟨b - (a : ℝ), sub_pos.mpr h⟩
    have : a + c = b := Subtype.ext (add_sub_cancel ..)
    rw [← this, add]
    linarith [nn c]
  have le (a b : PosReal) : (b : ℝ) * f a ≤ (a : ℝ) * f b := by
    by_contra! h
    have hp : 0 < f a := pos_of_mul_pos_right ((mul_nonneg a.2.le (nn b)).trans_lt h) b.2.le
    obtain ⟨m,n,hm,hn,h₁,h₂⟩ :
        ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ f b / f a < (m : ℝ) / n ∧
          (m : ℝ) / n < (b : ℝ) / a := by
      have h' : f b / f a < (b : ℝ) / a := (div_lt_div_iff₀ hp a.2).mpr (by linarith)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h'
      have hq0 : 0 < q := by exact_mod_cast lt_of_le_of_lt (div_nonneg (nn b) hp.le) hq
      have hqn : 0 < q.num := Rat.num_pos.mpr hq0
      have eqn : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hqn.le
      refine ⟨q.num.toNat,q.den,by omega,q.den_pos,?_⟩
      rw [eqn, ← Rat.cast_def]
      exact ⟨hq,hq'⟩
    obtain ⟨A,hA⟩ := RateCopies.exists_of_pos hm a
    obtain ⟨B,hB⟩ := RateCopies.exists_of_pos hn b
    rw [div_lt_div_iff₀ hp (by positivity)] at h₁
    rw [div_lt_div_iff₀ (by positivity) a.2] at h₂
    have : f A ≤ f B := mono (by unfold RateCopies at *; linarith)
    rw [mul hA,mul hB] at this
    linarith
  have h := le_antisymm (le x 1) (le 1 x)
  exact (one_mul _).symm.trans h

@[expose] public section
/-- Concurrent family of states at all rates. -/
@[ext] structure Family (R : RateAtlas K) (G : Geo K) (A : Lab finiteKit) where
  atRate (w : PosReal) : State (G.pull (R w)) A
  coherence {a b w : PosReal} (h : a + b = w) :
    R.joinState h (atRate a) (atRate b) = atRate w

namespace Family

open Langlands

variable {R}
instance : CoeFun (R.Family G A) (fun _ => (w : PosReal) → State (G.pull (R w)) A) :=
  ⟨atRate⟩

attribute [coe] atRate

instance : Zero (R.Family G A) := ⟨⟨fun _ => 0,fun h => R.joinState_zero h _⟩⟩

@[simp] lemma zero_apply (w) : (0 : R.Family G A) w = 0 := rfl

lemma distance (x y : R.Family G A) (w) :
    dist (x w) (y w) ^ 2 = w.val * dist (x 1) (y 1) ^ 2 :=
  PosReal.additive (fun w => dist (x w) (y w)^2)
    (by intro _ _; rw [← x.coherence rfl, ← y.coherence rfl,dist_joinState_sq])
    (fun _ => sq_nonneg _) w

lemma eq (x y : R.Family G A) (h : x 1 = y 1) : x = y := by
  refine Family.ext <| funext fun w => dist_eq_zero.mp ?_
  have q := x.distance y w
  rw [h] at q
  simpa using q

instance : MetricSpace (R.Family G A) :=
  MetricSpace.induced (fun x => x 1) (fun x y => x.eq y) inferInstance

instance : CAT0 (R.Family G A) where
  comparison x y t ht ht' := by
    refine ⟨⟨fun w => interp (x w) (y w) t, ?_⟩, ?_⟩
    · intro a b w h
      rw [← x.coherence h, ← y.coherence h]
      let e := R.join h A
      change push e (interp (repeated (x a)) (repeated (y a)) t ⊗ₑ
        interp (repeated (x b)) (repeated (y b)) t) = _
      rw [← interp_tens, push_interp]
      rfl
    · intro z
      exact dist_interp_sq_le (x 1) (y 1) (z 1) ht ht'

lemma dist_sq_apply (x y : R.Family G A) (w) :
    dist (x w) (y w) ^ 2 = w.val * dist x y ^ 2 := x.distance y w

instance : CompleteSpace (R.Family G A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have hc (w : PosReal) : CauchySeq (fun n => x n w) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hw := w.property
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx (ε / Real.sqrt w) (by positivity)
    refine ⟨N,fun m hm n hn => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
    have hh := (lt_div_iff₀' (by positivity)).mp (hN m hm n hn)
    have hh' := (sq_lt_sq₀ (by positivity) hε.le).mpr hh
    rwa [mul_pow,Real.sq_sqrt hw.le, ← dist_sq_apply] at hh'
  choose y hy using fun w => cauchySeq_tendsto_of_complete (hc w)
  refine ⟨⟨y,?_⟩,?_⟩
  · intro a b w h
    refine tendsto_nhds_unique ?_ (hy w)
    have h' v : Tendsto (fun n => repeated (x n v)) atTop (𝓝 (repeated (y v))) := hy v
    suffices t : Tendsto (fun n => R.joinState h (x n a) (x n b)) atTop
        (𝓝 (R.joinState h (y a) (y b))) from t.congr (fun n => (x n).coherence h)
    exact ((h' a).tens (h' b)).pushState _
  · rw [Metric.tendsto_nhds]
    have f := Metric.tendsto_nhds.mp (hy 1)
    exact f

lemma interp_one (x y : R.Family G A) (t) :
    (interp x y t) 1 = interp (x 1) (y 1) t :=
  (show Isometry (fun x : R.Family G A => x 1) from fun _ _ => rfl).interp ..

lemma interp_apply (x y : R.Family G A) (w t) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (interp x y t) w = interp (x w) (y w) t := by
  apply dist_eq_zero.mp
  have h := dist_interp_sq_le (x w) (y w) ((interp x y t) w) ht ht'
  rw [dist_comm (x w),dist_comm (y w), dist_sq_apply,dist_sq_apply,dist_sq_apply,
    dist_interp_left x y ht ht',dist_interp_right x y ht ht'] at h
  rw [dist_comm, ← sq_eq_zero_iff]
  exact le_antisymm (h.trans_eq (by ring)) (sq_nonneg _)

end Family

end

end OAI.NumberTheory.Langlands.RateAtlas
