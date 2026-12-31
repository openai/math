module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial.TrialTest
import OAI.NumberTheory.Langlands.WeightMonodromy.ProbeMove
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbeRead
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.GlassMove

/-!
Finite determination, uniformly over zoom and over realizations of WChip.
Uses only the action axiom for Teichmüller elements, not the realization theorem.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe

open ArithmeticGeometry.Langlands Langlands

open Langlands.EN WChip Analysis.Langlands.Square MT _root_.MeasureTheory Adic
open scoped Langlands.Ac

variable {p : ℕ} [Fact p.Prime]

lemma digit_deep (x : AinfC p) {l k : ℕ}
    (h : proj p l (k+l : ℕ) x = 0) (i) (hi : i < l) :
    Deep p (x.digit i) ((p:ℝ)^k) := by
  let m := k+l
  let y := x.digit i
  have e : Ball.proj p 1 (root p ((m:ℤ)-i) y) = 0 := by
    have aux : (root p m y)^(p^i) = root p m (x.coeff i) := by
      unfold root y
      rw [← map_pow, ← map_pow, WittVector.digit_pow]
    rw [← root_pow, aux]
    exact (coeff_proj p l m x ⟨i,hi⟩).symm.trans
      (by rw [show proj p l m x = 0 from h, Stack.coeff_zero])
  rw [← Int.ofNat_sub (show i ≤ m from by unfold m; omega)] at e
  have g := (Ball.deep e).pow (p^(m-i))
  rw [root_pow, sub_self, root_zero, Nat.cast_one, mul_one,Nat.cast_pow] at g
  change ‖y‖ ≤ pRad p _
  have b := g.mono (pow_le_pow_right₀ (Thread.one_lt_p p).le
    (show k ≤ m-i from by unfold m; omega))
  change ‖y.val.sharp‖ ≤ pRad p _ at b
  rwa [Tilt.norm_sharp] at b

variable [Env] {G : Geo finiteKit} [Control G] [Split G]

lemma kill_teich (T : Type) [Finite T] [AddCommGroup T] [PPow p T]
    {s h} (C : WChip G p .base s) (hh : 0 ≤ h)
    (x : unitBall (Tilt p (Cp p))) {k : ℕ} (hx : Deep p x ((p:ℝ)^k))
    (bill : h * Real.exp (-s) ≤ (p:ℝ)^k * Real.log p) :
    C.actAt T h (WittVector.teichmuller p x) = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨d,hd⟩ := exists_depth p hx0
  have low := hx.le hd.shallow
  have high := mul_le_mul_of_nonneg_right low (Real.log_pos (Thread.one_lt_p p)).le
  have e : spend .base p d (flat p s h) = 0 := by
    funext y
    apply max_eq_right
    rw [sub_nonpos, le_div_iff₀ (radius_pos y)]
    refine le_trans ?_ high
    by_cases hy : y.2 ∈ shell p s
    · rw [flat_apply _ hy, max_eq_right hh]
      exact (mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg hy.1)) hh).trans bill
    · rw [flat_outside _ hy, zero_mul]
      exact (mul_nonneg hh (Real.exp_pos _).le).trans bill
  have a := C.teich T (valid_flat p s h) x hd
  rw [C.val_flat, Mor.push_top, e, C.val_zero] at a
  rw [actAt_apply]
  apply Mor.ext; intro y
  have b := a.le (Mor.mem_range.mpr ⟨y,rfl⟩)
  simpa using b

variable {T : Type} [Finite T] [AddCommGroup T] [PPow p T]

lemma kill_proj {s h} (C : WChip G p .base s) {l : ℕ}
    (tl : ∀ x : T, p^l • x = 0) (hh : 0 ≤ h)
    {k : ℕ} (bill : h * Real.exp (-s) ≤ (p:ℝ)^k * Real.log p)
    (x : AinfC p) (hx : proj p l (k+l : ℕ) x = 0) :
    C.actAt T h x = 0 := by
  rw [apply_eq_sum p l (C.actAt T h) ?_ x]
  · refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [kill_teich _ C hh _ (digit_deep x hx i (Finset.mem_range.mp hi)) bill, zero_mul]
  · have e : G.socket.castAt h (p^l • AddMonoidHom.id T) = 0 := by
      rw [show p^l • AddMonoidHom.id T = 0 from AddMonoidHom.ext tl]
      rw [Socket.castAt,map_zero,AF.map_zero]
    rw [Socket.castAt, map_nsmul, G.socket.castMap_id, ← Mor.natCast_def,
        ← AF.endHom_apply, map_natCast, Nat.cast_pow] at e
    exact e

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {d : Drift p}

lemma ray_congr (P : Probe Ω d) (C : WChip G p .base P.level)
    {l k : ℕ} (tl : ∀ x : P.T, p^l • x = 0) {h} (hh : 0 ≤ h)
    (bill : h * Real.exp (-P.level) ≤ (p:ℝ)^k * Real.log p)
    {x y} (e : ∀ a b, proj p l (k+l : ℕ) (P.coeff x a b) =
      proj p l (k+l : ℕ) (P.coeff y a b)) :
    P.ray C x h = P.ray C y h := by
  have eq : (G.socket.W.eval h).map (P.arrow C x) =
      (G.socket.W.eval h).map (P.arrow C y) := by
    rw [arrow,arrow,AF.map_sum,AF.map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [AF.map_seq,AF.map_seq]
    congr 1
    rw [paint_sum C _ (P.coeff x a),paint_sum C _ (P.coeff y a),
        AF.map_sum,AF.map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Mor.mul_def,Mor.mul_def,AF.map_seq,AF.map_seq]
    congr 1
    have t := kill_proj C tl hh bill (P.coeff x a b - P.coeff y a b)
      (by rw [map_sub,e,sub_self])
    rw [map_sub, sub_eq_zero] at t
    exact t
  rw [ray,ray,point,point,eq]

lemma same_proj (P : Probe Ω d)
    {l k : ℕ} (tl : ∀ x : P.T, p^l • x = 0) {D}
    (bill : D * Real.exp (-P.level) ≤ (p:ℝ)^k * Real.log p)
    {x y} (e : ∀ a b, proj p l (k+l : ℕ) (P.coeff x a b) =
      proj p l (k+l : ℕ) (P.coeff y a b)) :
    P.Same D x y := by
  intro t ht z hz G _ _ C
  refine ray_congr (P.zoom z) C (l := l) (k := k) tl (mul_nonneg ht.1 hz.le) ?_ e
  apply le_trans _ bill
  change t * z * Real.exp (-(P.level + Real.log z)) ≤ _
  rw [add_comm, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hz,
    mul_assoc, ← mul_assoc z, mul_inv_cancel₀ hz.ne', one_mul]
  exact mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos _).le

public theorem partition (P : Probe Ω d) (q : d.Trial) (D : ℝ) :
    ∃ (Y : Type) (_ : Finite Y) (f : q.U → Y),
      ∀ x y, f x = f y → P.Same D x.val y.val := by
  obtain ⟨l,tl⟩ := PPow.bound (p := p) (T := P.T)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (D * Real.exp (-P.level) / Real.log p) (Thread.one_lt_p p)
  have bill := (div_le_iff₀ (Real.log_pos (Thread.one_lt_p p))).mp hk.le
  let c (a : P.J) (b : P.I) (n : Fin l) i :=
    Ball.proj p 1 (root p (k+l : ℕ) ((P.coeff (q.pt i) a b).coeff n))
  let U := {i | 0 < q.τ i}
  let S a b n := c a b n '' U
  have : ∀ a b n, Finite (S a b n) :=
    fun a b n => (P.read q a b (k+l) n).2
  let ι (x : q.U) : q.Ω := .inr (.inl x)
  let f (x : q.U) a b n : S a b n :=
    ⟨c a b n (ι x),⟨ι x,show (0:ℝ) < 1 from zero_lt_one,rfl⟩⟩
  refine ⟨_,inferInstance,f,fun x y e => same_proj P tl bill (fun a b => ?_)⟩
  refine Stack.ext (fun n => ?_)
  rw [coeff_proj,coeff_proj]
  exact congrArg Subtype.val (congrFun (congrFun (congrFun e a) b) n)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
