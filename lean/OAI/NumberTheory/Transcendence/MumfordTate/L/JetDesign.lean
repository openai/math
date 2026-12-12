module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Complexity
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec

import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import OAI.NumberTheory.Transcendence.Shared.Exponential

/-!
# Design of the analytic jet programs

The tapes here are designed for high accuracy of analytic continuation on a
specified loop. Their chains of centers are over ℚ(i). We choose them with
moderate (explicitly, fixed-height exponential tower) height and complexity.

This is part of the proof of `JetTheorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Jet

open Curves Curves.Kernel Metric
open Real (exp)

open Path.Homotopic.Quotient

variable {B : Base} {R r k b H : ℝ}
variable {q : ℕ} {u : ℕ → B.Loop} {t : Tape qbar}


/-- Location along analytic continuation. In the unramified part
we remember path classes; in the initial cusp disk just coordinates. -/
inductive Beacon (B : Base)
  | cusp (z : ℂ)
  | point {x : B.plane} (p : πpath B.anchor x)

namespace Beacon

def center : Beacon B → ℂ
  | cusp z => z
  | @point _ x _ => x

def Ready (R : ℝ) (i : ℕ) : Beacon B → Prop
  | cusp z => ‖z‖ ≤ (B.a:ℝ)
  | point p => Short (4*R) i p

/-- A cusp step, an ordinary step or the transition. -/
inductive EdgeStep (R : ℝ) : Beacon B → Beacon B → Prop
  | cuspStep (z w) : EdgeStep R (.cusp z) (.cusp w)
  | transition : EdgeStep R (.cusp B.a) (.point (.refl B.anchor))
  | go {x y : B.plane} (p : πpath B.anchor x) (e : Edge (4*R) x y) :
      EdgeStep R (.point p) (.point (p.trans (direct x y)))

structure Walks (R ε : ℝ) (v : ℕ → Beacon B) (n : ℕ) (dest : Beacon B) : Prop where
  start : v 0 = .cusp 0
  finish : v n = dest
  ready : ∀ i ≤ n, (v i).Ready R i
  edge : ∀ i < n, EdgeStep R (v i) (v (i+1))
  step : ∀ i < n, dist (v i).center (v (i+1)).center ≤ ε

end Beacon

lemma small_a (B : Base) : (B.a:ℝ) ≤ 1 := by
  have h : 10 * (B.a:ℝ) ≤ 1 := by exact_mod_cast B.small
  linarith

lemma Beacon.Ready.norm {v : Beacon B} {i} (hv : v.Ready R i)
    (hR : 1 ≤ R) : ‖v.center‖ ≤ 4*R := by
  cases v with
  | cusp z => exact le_trans hv ((small_a B).trans (by linarith))
  | point p => exact (Short.target hv).norm_le

/-- Design parameters.

* `r = 100 R` is the radius used for localization.
* `k` is the overhead constant. We choose the route mesh so that we can
use `k` also to set the accuracy of Taylor continuation.
* `b` is a local budget (for relative tape widths, etc.).
* `H` is much larger than the budgets here.
-/
structure Design (B : Base) (R r k b H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar) :
    Prop extends JetGeometry B R where
  qR : q ≤ R
  loops : ∀ i < q, Quick R (u i)
  r_eq : r = 100 * R
  k_eq : k = overhead r
  bk : k ≤ b
  reserve : b^100 ≤ H
  special : t.Special B.a b
  lengths (m j) : j ≤ t.depth → t.len m j = Continuation.len m j
  routes (i) : i < q → ∃ v, Beacon.Walks R (exp (-1000*k)) v t.depth (.point (u i)) ∧
    ∀ j < t.depth, (t.center i j : ℂ) = (v (t.depth - j)).center


namespace Design
variable (d : Design B R r k b H q u t)
include d

lemma Rr : R ≤ r := by rw [d.r_eq]; linarith only [d.large]
lemma geom : JetGeometry B r := d.toJetGeometry.mono d.Rr
lemma rpos : 0 < r := d.geom.pos
lemma rk : r ≤ k := by rw [d.k_eq]; exact overhead_ge d.geom.one_le
lemma k100 : 100 * R ≤ k := d.r_eq ▸ d.rk
lemma kg : 10000 ≤ k := by linarith only [d.k100, d.large]
lemma k1 : 1 ≤ k := (by norm_num : (1:ℝ) ≤ 10000).trans d.kg
lemma kpos : 0 < k := one_pos.trans_le d.k1
lemma bg : 10000 ≤ b := d.kg.trans d.bk
lemma b1 : 1 ≤ b := d.k1.trans d.bk
lemma bpos : 0 < b := one_pos.trans_le d.b1
lemma bH : b ≤ H := (le_self_pow₀ d.b1 (by decide)).trans d.reserve
lemma H1 : 1 ≤ H := d.b1.trans d.bH
lemma qk : q ≤ k := d.qR.trans (d.Rr.trans d.rk)
lemma qb : q ≤ b := d.qk.trans d.bk

lemma final_special : t.Special B.a H := by
  obtain ⟨n, hn₀, hn, he⟩ := d.special.cleared
  exact { d.special with
    depth_le := d.special.depth_le.trans d.bH
    size_le := fun j => (d.special.size_le j).trans d.bH
    arch := fun σ i j => (d.special.arch σ i j).trans d.bH
    cleared := ⟨n, hn₀, hn.trans d.bH, he⟩
  }

end Design

/-! ## Gaussian rationals -/

private def Cleared (D : ℕ) (z : ℂ) : Prop :=
  ∃ m n : ℤ, (D:ℂ) * z = m + n * Complex.I

private lemma Cleared.lift {D : ℕ} {z : ℂ} (h : Cleared D z) (hd : 0 < D) :
    ∃ v : qbar, (v:ℂ) = z ∧ ∀ σ : qbar →+* ℂ, ‖σ v‖ = ‖z‖ := by
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨m,n,hz⟩ := h
  rw [mul_comm, ← eq_div_iff hd'] at hz
  have hI : Complex.I ∈ qbar := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [Complex.I_sq]; exact isIntegral_one.neg)
  let i : qbar := ⟨Complex.I, hI⟩
  have hi : i^2 = -1 := Subtype.ext Complex.I_sq
  refine ⟨(m + n*i) / D, ?_, ?_⟩
  · simp [i, hz]
  · intro σ
    rw [map_div₀, map_add, map_mul, map_intCast, map_intCast, map_natCast]
    have hh : (σ i)^2 = Complex.I^2 := by rw [← map_pow, hi, Complex.I_sq, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e
    · rw [e, ← hz]
    · rw [← RCLike.norm_conj z, hz]
      simp [e]


private lemma cleared_base (B : Base) (N : ℕ) :
    Cleared (N * B.a.den) B.a := by
  refine ⟨N * B.a.num, 0, ?_⟩
  push_cast
  rw [zero_mul, add_zero, mul_assoc]
  congr 1
  exact_mod_cast B.a.den_mul_eq_num

private lemma cleared_grid {N H : ℕ} {z} (h : GridPoint N H z) (hn : 0 < N) (D : ℕ) :
    Cleared (N * D) z := by
  obtain ⟨u,v,-,-,rfl⟩ := h
  refine ⟨D * u, D * v, ?_⟩
  push_cast
  rw [mul_comm (N:ℂ), mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  ring

/-! ## Nil, append -/

namespace Beacon

variable {ε : ℝ} {D n : ℕ} {x y : Beacon B}

private def Reaches (R ε : ℝ) (D n : ℕ) (x : Beacon B) : Prop :=
  ∃ v : ℕ → Beacon B, Walks R ε v n x ∧ ∀ i < n, Cleared D (v i).center

private lemma here (B : Base) (R ε : ℝ) (D : ℕ) :
    Reaches R ε D 0 (.cusp (B := B) 0) :=
  ⟨fun _ => .cusp 0, ⟨rfl, rfl, fun i _ => show ‖(0:ℂ)‖ ≤ _ from
    norm_zero.trans_le B.pos_real.le, by simp, by simp⟩, by simp⟩

private lemma Reaches.next (h : Reaches R ε D n x) (hc : Cleared D x.center)
    (hr : x.Ready R n → y.Ready R (n+1)) (he : EdgeStep R x y)
    (hd : dist x.center y.center ≤ ε) :
    Reaches R ε D (n+1) y := by
  obtain ⟨v,hv,cv⟩ := h
  let w := fun i => if i ≤ n then v i else y
  have hw (i) (hi : i ≤ n) : w i = v i := ite_eq_left hi
  have hx : w n = x := (hw _ le_rfl).trans hv.finish
  have hy : w (n+1) = y := ite_eq_right (by omega)
  refine ⟨w, ⟨(hw 0 (Nat.zero_le _)).trans hv.start, hy, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases lt_or_eq_of_le hi with hi|rfl
    · rw [hw i (by omega)]; exact hv.ready i (by omega)
    · rw [hy]; exact hr (hv.finish ▸ hv.ready _ le_rfl)
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi|rfl
    · rw [hw i hi.le, hw _ hi]; exact hv.edge i hi
    · rwa [hx, hy]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi|rfl
    · rw [hw i hi.le, hw _ hi]; exact hv.step i hi
    · rwa [hx, hy]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi|rfl
    · rw [hw i hi.le]; exact cv i hi
    · rwa [hx]


private lemma start (hg : JetGeometry B R)
    {N : ℕ} (hn : 0 < N) (he : 1 / (N:ℝ) ≤ ε) :
    Reaches R ε (N * B.a.den) (N+1) (.point (.refl B.anchor)) := by
  let z : ℕ → ℂ := fun i => i / (N:ℂ) * B.a
  have hn' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h (i) (hi : i ≤ N) :
      Reaches R ε (N * B.a.den) i (.cusp (B := B) (z i)) := by
    induction i with
    | zero =>
      rw [show z 0 = 0 by simp [z]]
      exact here ..
    | succ i ih =>
      refine (ih (by omega)).next ?_ (fun _ => ?_) (.cuspStep ..) ?_
      · refine ⟨i * B.a.num, 0, ?_⟩
        dsimp only [center, z]
        push_cast
        rw [← (show (B.a.den:ℂ) * (B.a:ℂ) = B.a.num by exact_mod_cast B.a.den_mul_eq_num),
          zero_mul, add_zero]
        field_simp
      · simp only [Ready, z, norm_mul, B.norm_a, norm_div, Complex.norm_natCast]
        exact mul_le_of_le_one_left B.pos_real.le ((div_le_one (by positivity)).mpr
          (Nat.cast_le.mpr hi))
      · rw [center, center, dist_comm, dist_eq_norm,
          show z (i+1) - z i = B.a / (N:ℂ) by unfold z; rw [Nat.cast_add, Nat.cast_one]; ring,
          norm_div, Complex.norm_natCast, B.norm_a]
        exact (div_le_div_of_nonneg_right (small_a B) (by positivity)).trans he
  have ho := h N le_rfl
  rw [show z N = B.a by unfold z; rw [div_self hn', one_mul]] at ho
  refine ho.next (cleared_base B N) (fun _ => ?_) .transition ?_
  · exact (Short.refl (hg.anchor.mono hg.pos (show R ≤ 4*R by linarith [hg.large]))).mono_length
      (Nat.zero_le _)
  · change dist (B.a:ℂ) B.a ≤ ε
    rw [dist_self]
    exact (by positivity : 0 ≤ 1/(N:ℝ)).trans he


private lemma of_link (hg : JetGeometry B R)
    {N H : ℕ} (hn : 0 < N) (he : 1 / (N:ℝ) ≤ ε)
    {x} {p : πpath B.anchor x}
    (hp : Link (fun x => GridPoint N H x)
      (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) n p) :
    Reaches R ε (N * B.a.den) (N+1+n) (.point p) := by
  induction hp with
  | refl => exact start hg hn he
  | @step n y z p hp hy e ih =>
    refine ih.next ?_ (fun hr => Short.step hr e.1) (.go p e.1) e.2
    cases n with
    | zero =>
      cases hp
      exact cleared_base ..
    | succ _ => exact cleared_grid (hy (Nat.succ_pos _)) hn _

private lemma of_loop (hg : JetGeometry B R) (he : 0 < ε) (he' : ε ≤ 1/R)
    {p : B.Loop} (hp : Quick R p)
    {N m : ℕ} (hN : N = ⌈100 / ε⌉₊)
    (hm : m = N+1+(⌈R⌉₊*⌈100 * R / ε⌉₊+2)) :
    Reaches R ε (N * B.a.den) m (.point p) := by
  subst m N
  refine of_link hg (by positivity) ?_ (Short.refine hp hg.one_le he he')
  rw [div_le_iff₀' (by positivity)]
  exact (by norm_num : (1:ℝ) ≤ 100).trans ((div_le_iff₀ he).mp (Nat.le_ceil _))

end Beacon


private lemma limits {ε : ℝ} (hg : JetGeometry B R)
    (hk : k = overhead (100*R)) (he : ε = exp (-1000*k))
    {N m : ℕ} (hN : N = ⌈100 / ε⌉₊)
    (hm : m = N+1+(⌈R⌉₊*⌈100 * R / ε⌉₊+2)) :
    ∃ b, k ≤ b ∧ 4*R ≤ b ∧ ε ≤ 1/R ∧ b^100 ≤ jetCost R ∧
      ((N * B.a.den : ℕ) : ℝ) ≤ b ∧ (m:ℝ) ≤ b ∧ 2^m ≤ b := by
  have hR := hg.pos
  have hr : 100*R ≤ k := by rw [hk]; exact overhead_ge (by linarith only [hg.large])
  have ht (i) := hg.large.trans (ExpTower.self_le _ i)
  have h1000 : 1000 ≤ exp^[1] R :=
    (show 1000 ≤ (100:ℝ)*100 by norm_num).trans (ExpTower.mul_le (by norm_num)
      (n := 0) hg.large hg.large)
  have kh : k ≤ exp^[3] R := by
    rw [hk, overhead]
    exact ExpTower.pow_le (by positivity)
      (ExpTower.mul_le (n := 0) hR.le hg.large le_rfl) ((by norm_num : ((200:ℕ):ℝ) ≤ 1000).trans h1000)
  have ht' : ε⁻¹ ≤ exp^[5] R := by
    rw [he, neg_mul, Real.exp_neg, inv_inv, Function.iterate_succ_apply']
    exact Real.exp_monotone (ExpTower.mul_le (by linarith only [hR, hr])
      (h1000.trans (ExpTower.mono_height R (by decide))) kh)
  have he0 : 0 ≤ ε⁻¹ := by rw [he]; positivity
  have N₀ : (N:ℝ) ≤ exp^[7] R := by
    rw [hN, div_eq_mul_inv]
    exact ExpTower.ceil_le (ExpTower.mul_le he0 (ht _) ht')
  have one (i) := hg.one_le.trans (ExpTower.self_le _ i)
  have two (i) := (by norm_num : (2:ℝ) ≤ 100).trans (ht i)
  have m₀ : (m:ℝ) ≤ exp^[10] R := by
    rw [hm, div_eq_mul_inv]
    push_cast
    exact ExpTower.add_le
      (ExpTower.add_le (N₀.trans (ExpTower.mono_height R (by decide))) (one _))
      (ExpTower.add_le (ExpTower.mul_le (by positivity)
        (ExpTower.ceil_le (ExpTower.self_le ..))
        (ExpTower.ceil_le (ExpTower.mul_le he0
          (ExpTower.mul_le hR.le (ht _) (ExpTower.self_le ..)) ht'))) (two _))
  have kh' := kh.trans (ExpTower.mono_height R (by decide : 3 ≤ 12))
  refine ⟨exp^[12] R, kh', le_trans (by linarith only [hR, hr]) kh', ?_, ?_, ?_,
    m₀.trans (ExpTower.mono_height R (by decide)),
    ExpTower.pow_le (by norm_num) (two _) m₀⟩
  · rw [he, neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hR ((show R ≤ 1000*k by linarith).trans
      (ExpTower.self_le_exp _))
  · exact (ExpTower.pow_le (ExpTower.nonneg hR.le _) le_rfl (by simpa using ht 12)).trans
      (ExpTower.mono_height R (by decide))
  · rw [Nat.cast_mul]
    exact (ExpTower.mul_le (by positivity) N₀ (hg.denom.trans (ExpTower.self_le ..))).trans
      (ExpTower.mono_height R (by decide))


/-- Choose one tape, before any terminal request. -/
theorem exists_design (hg : JetGeometry B R) (hq : q ≤ R)
    (hu : ∀ i < q, Quick R (u i)) :
    ∃ r k b t, Design B R r k b (jetCost R) q u t := by
  generalize hk : overhead (100*R) = k
  generalize he : exp (-1000*k) = ε
  generalize hN : ⌈100 / ε⌉₊ = N
  generalize hm : N+1+(⌈R⌉₊*⌈100 * R / ε⌉₊+2) = m
  obtain ⟨b, bk, rb, he1, reserve, den, mb, two⟩ :=
    limits hg hk.symm he.symm hN.symm hm.symm
  have he0 : 0 < ε := by rw [← he]; exact Real.exp_pos _
  have hn : 0 < N := by rw [← hN]; positivity
  have hd := Nat.mul_pos hn B.a.den_pos
  have mp : 0 < m := by omega
  let p := fun i => if i < q then u i else refl B.anchor
  have hp i : Quick R (p i) := by
    dsimp only [p]
    split
    · exact hu i ‹_›
    · exact (Short.refl hg.anchor).mono_length (Nat.zero_le _)
  choose v walk clean using fun i => Beacon.of_loop hg he0 he1 (hp i) hN.symm hm.symm
  have end_eq i : (v i m).center = B.a := by rw [(walk i).finish]; rfl
  have clean' i j : Cleared (N * B.a.den) (v i (m-j)).center := by
    rcases lt_or_eq_of_le (Nat.sub_le m j) with h|h
    · exact clean i _ h
    · rw [h, end_eq]
      exact cleared_base ..
  choose c coe arch using fun i j => (clean' i j).lift hd
  let t : Tape qbar := ⟨m, fun j => 2 ^ min m (j+1), c⟩
  refine ⟨_, k, b, t, hg, hq, hu, rfl, hk.symm, bk, reserve, ?_, ?_, ?_⟩
  · refine ⟨mp, mb, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp [t]; positivity
    · intro j; dsimp [t]; push_cast
      exact (pow_le_pow_right₀ (by norm_num) (min_le_left ..)).trans two
    · intro i j h
      exact pow_le_pow_right₀ (by decide) (min_le_min le_rfl (Nat.succ_le_succ h))
    · intro i
      apply Subtype.ext
      simpa [t, end_eq] using coe i 0
    · intro σ i j
      exact (arch i j σ).trans_le
        ((((walk i).ready _ (Nat.sub_le m j)).norm hg.one_le).trans rb)
    · refine ⟨_, hd, den, fun i j => ?_⟩
      dsimp only [t]; rw [coe]; exact clean' i j
  · rintro l (_|j) h
    · rfl
    · rw [t.len_succ, Continuation.len_eq]
      dsimp only [t]
      rw [min_eq_right (show j+1 ≤ m from h)]
  · intro i hi
    rw [he, ← (show p i = u i by exact ite_eq_left hi)]
    exact ⟨v i, walk i, fun j _ => coe i j⟩

/-! ## Disks along the route -/

namespace Design
variable (d : Design B R r k b H q u t)
include d

lemma rad : exp (-k) ≤ 1/k := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le d.kpos (ExpTower.self_le_exp _)

lemma rad4 : exp (-k) ≤ 1/(4*R)/4 := by
  rw [div_div]
  exact d.rad.trans (one_div_le_one_div_of_le (by linarith [d.large])
    (by linarith only [d.k100, d.large]))

lemma rad4' : exp (-k) < 1/(4*R) := by
  linarith only [d.rad4, Real.exp_pos (-k)]

lemma radR : exp (-k) < 1/R :=
  d.rad4'.trans_le (one_div_le_one_div_of_le d.pos (by linarith [d.large]))

lemma rad_a : exp (-k) ≤ (B.a:ℝ)/2 :=
  d.radR.le.trans ((div_le_iff₀ d.pos).mpr (by linarith only [d.clear]))

lemma R4 : 1 ≤ 4*R := by linarith [d.large]
lemma R4pos : 0 < 4*R := one_pos.trans_le d.R4
lemma R4r : 4*R ≤ r := by rw [d.r_eq]; linarith [d.large]

lemma reach_out {x : B.plane} (hx : InCore (4*R) x) {z : ℂ}
    (hz : z ∈ closedBall (x:ℂ) (exp (-k))) :
    (toU B.poles z : ℂ) = z ∧ Edge r x (toU _ z) := by
  have he := coe_toU (hx.ball_subset ((mem_closedBall.mp hz).trans_lt d.rad4'))
  refine ⟨he, (Edge.of_close hx d.R4 ?_).mono (by linarith [d.large]) ?_⟩
  · rw [Subtype.dist_eq, he, dist_comm]
    exact (mem_closedBall.mp hz).trans d.rad4
  · rw [d.r_eq]; linarith [d.large]

lemma anchor_reach {z : ℂ} (hz : z ∈ closedBall (B.a:ℂ) (exp (-k))) :
    (toU B.poles z : ℂ) = z ∧
    Short r 1 (direct B.anchor (toU _ z)) ∧
    dist B.anchor (toU _ z) ≤ 1 / overhead r := by
  obtain ⟨he, edge⟩ := d.reach_out
    (d.toJetGeometry.anchor.mono d.pos (by linarith [d.large])) hz
  refine ⟨he, edge.short, ?_⟩
  rw [Subtype.dist_eq, he, dist_comm, ← d.k_eq]
  exact (mem_closedBall.mp hz).trans d.rad

lemma walk_near {v : Beacon B} {i} (hv : v.Ready R i) :
    ‖v.center - (B.a:ℂ)‖ ≤ exp k :=
  (norm_sub_le ..).trans <| (add_le_add (hv.norm d.one_le) (B.norm_a.le.trans (small_a B))).trans <|
    (show 4*R+1 ≤ k by linarith only [d.k100, d.large]).trans (ExpTower.self_le_exp _)

end Design
end OAI.NumberTheory.Transcendence.MumfordTate.L.Jet
