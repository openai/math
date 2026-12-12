module

public import OAI.NumberTheory.Transcendence.Deep.N.Triangular
import OAI.NumberTheory.Transcendence.Deep.N.Depth

/-!
# Approximation along an increasing field tower

An element of the window is to be approximated by a polynomial
read on a branch, or even on an uncertain tail above that branch.
We are allowed a cheap tower of fields; the element should vary
in Lipschitz fashion under the automorphisms fixing each level.

As in §N, take successive symbols from low to high in the
nilpotent filtration. For each symbol, use Ax approximants
on the whole tower. Lifting **increments** maintains the needed
automorphism control and takes care of the uncertain tail.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial Module
open Ultrametric
open scoped Ultrametric.SubfieldInstances

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p


namespace Window

@[expose] public section

/-- Hypotheses on the field tower for approximation. -/
structure Ladder (W : Window p l) (w : Pair p) (j : ℕ) (Z : ℕ → IF) (B : ℝ) : Prop where
  base : W.base ≤ B
  loss : N.loss p ≤ B
  fd (n) : FiniteDimensional K (Z n)
  up : Monotone Z
  contains (n) : w.T (j+n) ≤ Z n
  cheap (n) : W.Cheap w (j+n) (Z n) B

/-- Regularity with respect to Galois action on a finite segment. -/
structure Regular (W : Window p l) (Z : ℕ → IF) (m : ℕ) (a : W.R) (M : ℝ) : Prop where
  norm : ‖a‖ ≤ M
  lip {n} : n ≤ m → ∀ g, Fix g (Z n) → ‖W.act g a - a‖ ≤ M * δ p n

end

variable {W : Window p l} {w : Pair p} {j : ℕ} {B : ℝ}
variable {Z : ℕ → IntermediateField (PX.K p) (PX.C p)} {m : ℕ} {a b : W.R} {M : ℝ}

lemma Regular.add (ha : W.Regular Z m a M) (hb : W.Regular Z m b M) :
    W.Regular Z m (a + b) M :=
  ⟨add_le_of ha.norm hb.norm, fun e g h => by
    rw [map_add,add_sub_add_comm]
    exact add_le_of (ha.lip e g h) (hb.lip e g h)⟩

lemma Regular.sub (ha : W.Regular Z m a M) (hb : W.Regular Z m b M) :
    W.Regular Z m (a - b) M :=
  ⟨sub_le_of ha.norm hb.norm, fun e g h => by
    rw [map_sub,sub_sub_sub_comm]
    exact sub_le_of (ha.lip e g h) (hb.lip e g h)⟩

public lemma Regular.mono {D} (ha : W.Regular Z m a M) (h : M ≤ D) :
    W.Regular Z m a D :=
  ⟨ha.norm.trans h, fun e g hx => (ha.lip e g hx).trans
    (mul_le_mul_of_nonneg_right h (δ_pos ..).le)⟩

lemma small_regular (hM : 0 ≤ M) (ha : ‖a‖ ≤ M * δ p m) :
    W.Regular Z m a M := by
  refine ⟨ha.trans (mul_le_of_le_one_right hM (δ_le ..)), fun e g _ => ?_⟩
  exact (sub_le_of ((W.norm_act g a).le.trans ha) ha).trans
    (mul_le_mul_of_nonneg_left (δ_anti _ e) hM)

variable (L : W.Ladder w j Z B)
include L

lemma Ladder.one : 1 ≤ B := W.one_le.trans L.base

namespace Ladder

lemma pos : 0 < B := zero_lt_one.trans_le L.one
lemma p_le : p ≤ B := W.ample.p_le.trans L.base

lemma sym {i} (hi : i < l) (ha : ‖W.t w ^ i * b‖ ≤ M) :
    ‖W.θ b‖ ≤ B * M :=
  (W.ample.symbol w i hi b).trans
    (mul_le_mul L.base ha (norm_nonneg _) L.pos.le)

/-- Symbol motion. We do not need norm control of `b` here. -/
lemma sym_lip {i} (hi : i < l) (ha : W.Regular Z m (W.t w ^ i * b) M)
    {n} (hn : n ≤ m) (g) (hg : Fix g (Z n)) :
    ‖g.val (W.θ b) - W.θ b‖ ≤ B^3 * M * δ p n := by
  have hB := L.pos
  have hM : 0 ≤ M := (norm_nonneg _).trans ha.norm
  have hd := δ_pos p n
  obtain ⟨u,hu⟩ : W.t w ^ i ∣ W.t (w.turn g)^i :=
    pow_dvd_pow_of_dvd ((W.ker _ _).mp (W.θ_t _)) _
  have ht : ‖W.θ (1-u)‖ ≤ B * (B * δ p n) := by
    refine L.sym hi ?_
    rw [mul_sub,mul_one,← hu]
    exact ((W.cost_t w j i).mono L.base).lip (w.turn_near (hg.mono (L.contains n)))
  have hz : ‖W.θ (u * W.act g b - b)‖ ≤ B * (M * δ p n) := by
    refine L.sym hi ?_
    rw [mul_sub, ← mul_assoc, ← hu, ← W.act_t, ← map_pow, ← map_mul]
    exact ha.lip hn g hg
  rw [map_sub,map_mul,W.θ_act] at hz
  refine trans_le_of ?_ (hz.trans ?_)
  · rw [← one_sub_mul,norm_mul,gal_norm]
    rw [map_sub,map_one] at ht
    exact (mul_le_mul ht (L.sym hi ha.norm) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  · rw [mul_assoc (B^3)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ L.one (by decide)) (by positivity)

lemma sym_approx {i} (hi : i < l) (ha : W.Regular Z m (W.t w ^ i * b) M) (hM : 0 < M)
    {n} (hn : n ≤ m) :
    ∃ x ∈ Z n, ‖W.θ b - x‖ ≤ B^4 * M * δ p n := by
  have := L.fd n
  have hB := L.pos
  have hd := δ_pos p n
  obtain ⟨x,hx⟩ := approx _ _ (by positivity) (L.sym_lip hi ha hn)
  exact ⟨x,x.prop,hx.trans ((mul_le_mul_of_nonneg_left L.loss (by positivity)).trans
    (le_of_eq (by ring)))⟩

end Ladder

omit L

/-- A symbol is attainable with two controls on a shifted lift. -/
def Hit (W : Window p l) (w : Pair p) (j : ℕ) (Z : ℕ → IF) (m i : ℕ)
    (A : ℝ) (x : Ω) : Prop :=
  ∃ y : Polynomial (Z m),
    W.θ (W.read w y) = x ∧
    W.Regular Z m (W.read w (X^i * y)) A ∧
    ∀ v, w.Near v (j+m) → ‖W.read w (X^i*y) - W.read v (X^i*y)‖ ≤ A * δ p m

lemma Hit.add {i A x x'} (h : W.Hit w j Z m i A x) (h' : W.Hit w j Z m i A x') :
    W.Hit w j Z m i A (x+x') := by
  obtain ⟨y,he,hr,hv⟩ := h
  obtain ⟨y',he',hr',hv'⟩ := h'
  refine ⟨y+y',by rw [map_add,map_add,he,he'], ?_⟩
  rw [mul_add,map_add]
  exact ⟨hr.add hr',fun v e => by
    rw [map_add,add_sub_add_comm]; exact add_le_of (hv v e) (hv' v e)⟩

include L
namespace Ladder

lemma chunk {n} (hn : n ≤ m) {x} (hx : x ∈ Z n)
    (e : ‖x‖ ≤ B^5 * M * δ p n) (hM : 0 ≤ M) (i : ℕ) :
    W.Hit w j Z m i (B^7 * M) x := by
  obtain ⟨y,hy,h⟩ := L.cheap n ⟨x,hx⟩
  let A := B^7 * M
  have hB := L.pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hc : Cost w (j+n) (fun v => W.read v (X^i * y)) (A * δ p n) := by
    simp only [map_mul,map_pow,W.read_X]
    refine (((W.cost_t w (j+n) i).mono L.base).mul h).mono ?_
    calc
      B * (B * ‖x‖) ≤ B * (B * (B^5 * M * δ p n)) := by gcongr
      _ = _ := by unfold A; ring
  have motion (k : ℕ) (hk : n ≤ k) (v) (hv : w.Near v (j+k)) :
      ‖W.read w (X^i*y) - W.read v (X^i*y)‖ ≤ A * δ p k := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← add_assoc] at hv
    rw [δ_add, ← mul_assoc]
    exact hc.lip hv
  let f := (inclusion (L.up hn)).toRingHom
  refine ⟨y.map f, ?_, ?_⟩
  · rw [W.read_map w f rfl, W.θ_read,hy]; rfl
  simp_rw [map_mul,map_pow,W.read_X, W.read_map _ f rfl, ← W.read_X (A := Z n),
    ← map_pow, ← map_mul]
  refine ⟨⟨hc.bound.trans (mul_le_of_le_one_right hA (δ_le ..)), ?_⟩, motion m hn⟩
  intro k _ g hg
  rcases le_total k n with hk|hk
  · exact (sub_le_of ((W.norm_act ..).le.trans hc.bound) hc.bound).trans
      (mul_le_mul_of_nonneg_left (δ_anti _ hk) hA)
  have := L.fd n
  rw [W.act_read _ g (hg.mono (L.up hk)),norm_sub_rev]
  exact motion k hk _ (w.turn_near (hg.mono (L.contains _)))

lemma ladder_hit {i} (hi : i < l) (ha : W.Regular Z m (W.t w ^ i * b) M) (hM : 0 < M)
    {n} (hn : n ≤ m) :
    ∃ x ∈ Z n, ‖W.θ b - x‖ ≤ B^4 * M * δ p n ∧ W.Hit w j Z m i (B^7 * M) x := by
  have hB := L.pos
  have h1 := L.one
  induction n with
  | zero =>
    obtain ⟨x,hx,he⟩ := L.sym_approx hi ha hM hn
    refine ⟨x,hx,he,L.chunk hn hx ?_ hM.le i⟩
    rw [δ_zero,mul_one] at he ⊢
    rw [← sub_sub_self (W.θ b) x]
    exact sub_le_of
      ((L.sym hi ha.norm).trans (by gcongr; exact le_self_pow₀ h1 (by decide)))
      (he.trans (by gcongr; decide))
  | succ n ih =>
    obtain ⟨x,hx,he,hh⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨y,hy,he'⟩ := L.sym_approx hi ha hM hn
    have hxy : ‖y - x‖ ≤ B^4 * M * δ p n :=
      trans_le_of ((norm_sub_rev ..).le.trans (he'.trans
        (mul_le_mul_of_nonneg_left (δ_anti _ (Nat.le_succ n)) (by positivity)))) he
    refine ⟨y,hy,he',?_⟩
    rw [← sub_add_cancel y x]
    refine (L.chunk hn (sub_mem hy (L.up (Nat.le_succ n) hx)) (hxy.trans ?_) hM.le i).add hh
    have hd := δ_pos p n
    have hp := zero_lt_one.trans (one_lt_p p)
    rw [δ_add, show δ p 1 = (p : ℝ)⁻¹ by simp [δ], ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left L.p_le (by positivity)).trans (le_of_eq (by ring))

/-- Advance by one symbol. -/
lemma advance {i} (hi : i < l) (ha : W.Regular Z m a M) (hM : 0 < M)
    (hdvd : W.t w ^ i ∣ a) :
    ∃ (r : W.R) (z : Polynomial (Z m)), W.Regular Z m r (B^7 * M) ∧
      W.t w ^ (i+1) ∣ r ∧
      ∀ v, w.Near v (j+m) → ‖a - (W.read v z + r)‖ ≤ B^7 * M * δ p m := by
  obtain ⟨b,rfl⟩ := hdvd
  obtain ⟨x,_,hx,y,he,hy,hv⟩ := L.ladder_hit hi ha hM le_rfl
  obtain ⟨c,hc,hn⟩ := W.small (W.θ b - x)
  have hB := L.pos
  have h1 := L.one
  have hd := δ_pos p m
  have hz : ‖W.t w ^ i * c‖ ≤ B^7 * M * δ p m := by
    refine (W.short_mul ..).trans (hn.trans ((mul_le_mul L.p_le hx (norm_nonneg _) hB.le).trans ?_))
    rw [show B * (B^4 * M * δ p m) = B^5 * M * δ p m by ring]
    gcongr
    decide
  refine ⟨_,X^i * y, ((ha.mono (le_mul_of_one_le_left hM.le
    (one_le_pow₀ h1))).sub hy).sub (small_regular (by positivity) hz), ?_, ?_⟩
  · rw [pow_succ,map_mul,map_pow,W.read_X, ← mul_sub, ← mul_sub]
    exact mul_dvd_mul_left _ ((W.ker ..).mp (by rw [map_sub,map_sub,hc,he,sub_self]))
  · intro v h
    have e (a b c d : W.R) : a - (b + (a - c - d)) = c - b + d := by abel
    rw [e]
    exact add_le_of (hv v h) hz

lemma recede (ha : W.Regular Z m a M) (hM : 0 < M)
    {i} (hi : i ≤ l) (hdvd : W.t w ^ i ∣ a) :
    ∃ y : Polynomial (Z m), ∀ v, w.Near v (j+m) →
      ‖a - W.read v y‖ ≤ (B^7)^(l-i) * M * δ p m := by
  have hB := L.pos
  have hd := δ_pos p m
  induction hi using Nat.decreasingInduction generalizing a M with
  | self =>
    rw [W.t_nil,zero_dvd_iff] at hdvd
    exact ⟨0,fun _ _ => by rw [hdvd,map_zero,sub_self,norm_zero]; positivity⟩
  | of_succ i hi ih =>
    obtain ⟨r,z,hr,hrd,h⟩ := L.advance hi ha hM hdvd
    obtain ⟨y,hy⟩ := ih hr (by positivity) hrd
    refine ⟨z+y,fun v hv => ?_⟩
    rw [map_add, show l-i=l-(i+1)+1 by omega, pow_succ, mul_assoc _ _ M]
    refine trans_le_of ((h v hv).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ L.one))) hd.le)) ?_
    rw [add_sub_add_left_eq_sub]
    exact hy v hv

public theorem approx (ha : W.Regular Z m a M) (hM : 0 < M) :
    ∃ y : Polynomial (Z m), ∀ v, w.Near v (j+m) →
      ‖a - W.read v y‖ ≤ (B^7)^l * M * δ p m :=
  L.recede ha hM l.zero_le (by simp)

end Ladder
end Window
end OAI.NumberTheory.Transcendence.Deep.N

end

/-!
## Scale for applying the estimates

`D` scales the tower; it is chosen independently of the window.
Above a degree ≤ b^m auxiliary field J we want a ladder starting
at Kummer depth Dm, to use through depth (D+1)m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial Module
open Ultrametric
open scoped Ultrametric.SubfieldInstances

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p


def span (w : Pair p) (d : ℕ) (J : IF) (n : ℕ) := w.T (d+n) ⊔ J

instance span_fd (w : Pair p) (d : ℕ) (J : IF) [FiniteDimensional K J] (n : ℕ) :
    FiniteDimensional K (span w d J n) := by
  unfold span
  infer_instance

structure Provision (b D : ℕ) (W : Window p l) (B : ℝ) : Prop where
  pos : 0 < D
  cube : W.base ^ 3 ≤ B
  spec {m} : 0 < m → ∀ (J : IF) [FiniteDimensional K J], finrank K J ≤ b^m →
    ∀ w, W.Ladder w (D*m) (span w (D*m) J) B

variable (p) in
theorem exists_provision (b : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ l (W : Window p l), ∃ B, Provision b D W B := by
  obtain ⟨D,hD,M,_,h⟩ := depth p b
  refine ⟨D,hD,fun l W => ?_⟩
  let d := max (W.base ^ 3) (max M (loss p))
  let B := d ^ 5 ^ l
  have h3 : W.base ^ 3 ≤ d := le_max_left ..
  have hd := (le_self_pow₀ W.one_le (by decide : 3 ≠ 0)).trans h3
  have hB : d ≤ B := le_self_pow₀ (W.one_le.trans hd) (by positivity)
  refine ⟨B,hD,h3.trans hB,?_⟩
  intro m hm J _ hJ w
  refine ⟨hd.trans hB, le_trans (le_max_right ..) (le_trans (le_max_right ..) hB),
    fun n => inferInstance, fun _ _ hn => sup_le_sup_right
      (w.mono (Nat.add_le_add_left hn _)) _, fun _ => le_sup_left, fun n => ?_⟩
  refine ((W.cheap_T w (D*m+n) (by positivity)).mono h3).raise
    le_sup_left (W.ample.p_le.trans hd) ?_
  exact (h m hm _ (Nat.le_add_right _ n) J hJ w).trans
    ((le_max_left ..).trans (le_max_right ..))

end OAI.NumberTheory.Transcendence.Deep.N
