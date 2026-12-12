module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionTags

/-!
# Successive approximation in tagged series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes}
variable (ι : PadicAlgCl p ≃+* ℂ) (s : ℕ) -- modulus

def ball (i : ℕ) : AddSubgroup Tagged where
  carrier := {u | ∀ x : ℕ, x ≡ 1 [MOD s] → ∀ n, ‖ι.symm ((u x).coeff n)‖ ≤ (p.val : ℝ)⁻¹ ^ i}
  zero_mem' x _ n := by
    rw [Pi.zero_apply, map_zero, map_zero, norm_zero]
    positivity
  add_mem' {u v} hu hv x hx n := by
    rw [Pi.add_apply, map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hu x hx n) (hv x hx n))
  neg_mem' {u} hu x hx n := by
    rw [Pi.neg_apply, map_neg, map_neg, norm_neg]
    exact hu x hx n

/-- Finite sums of stamps with cost controlled by valuation
(allow anything of valuation above cutoff). -/
inductive Chain (N : ℕ) [NeZero N] (L I d : ℕ) : Tagged → Prop
  | gen {u : Tagged} (i : ℕ) (h : u ∈ ball ι s i)
      (m : i < I → u ∈ stamps N (L * (d+i))) : Chain N L I d u
  | add {u v : Tagged} : Chain N L I d u → Chain N L I d v → Chain N L I d (u+v)

variable {ι s} {N : ℕ} [NeZero N] {i j d e L I B : ℕ} {u v : Tagged}

lemma ball_anti (h : i ≤ j) : ball ι s j ≤ ball ι s i := fun _ hg x hx n =>
  (hg x hx n).trans (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast p.property.pos)) h)

lemma integral_ball (h : ∀ x, u x ∈ integral) : u ∈ ball ι s 0 := by
  intro x _ n
  obtain ⟨z, hz⟩ := mem_integral.mp (h x) n
  rw [← hz, map_intCast, pow_zero]
  exact IsUltrametricDist.norm_intCast_le_one _ _

lemma ball_mul (hu : u ∈ ball ι s i) (hv : v ∈ ball ι s j) : u*v ∈ ball ι s (i+j) := by
  intro x hx n
  rw [Pi.mul_apply, PowerSeries.coeff_mul, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (hu x hx _) (hv x hx _) (norm_nonneg _) (by positivity)

lemma Chain.mul (hu : Chain ι s N L I d u) (hv : Chain ι s N L I e v) :
    Chain ι s N L I (d+e) (u*v) := by
  induction hu with
  | add _ _ a b => rw [add_mul]; exact a.add b
  | gen i h m =>
    induction hv with
    | add _ _ a b => rw [mul_add]; exact a.add b
    | gen j g n =>
      refine .gen (i+j) (ball_mul h g) (fun _ => ?_)
      rw [add_add_add_comm d, mul_add]
      exact stamps_mul (m (by omega)) (n (by omega))

lemma Chain.pow (hu : Chain ι s N L I 1 u) (d : ℕ) :
    Chain ι s N L I d (u^d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact .gen 0 (integral_ball (fun _ => integral.one_mem)) (fun _ => by
      rw [add_zero, mul_zero]; exact stamps_one)
  | succ d ih => rw [pow_succ]; exact ih.mul hu

lemma Chain.word {f : Series} (h : Chain ι s N L I 1 (flag (2+12*B) f))
    (w : Word) (hL : 12 ≤ L) : Chain ι s N L I w.deg (w.tag B f) := by
  rw [Word.tag_eval, Word.eval, Word.deg]
  have base {k : ℕ} {g : Series} (hk : k ≤ L) (hi : g ∈ integral) (m : flag k g ∈ stamps N k) :
      Chain ι s N L I 1 (flag k g) :=
    .gen 0 (integral_ball (flag_integral hi k)) (fun _ => by simpa using stamps_mono hk m)
  exact ((((base (by omega) qe_integral stamps_e).pow _).mul
    ((base (by omega) qa_integral stamps_a).pow _)).mul
    ((base hL qd_integral stamps_d).pow _)).mul (h.pow _)

lemma Chain.output (h : Chain ι s N L I d u) :
    ∃ v ∈ stamps N (L * (d+I)), u - v ∈ ball ι s I := by
  induction h with
  | add _ _ a b =>
    obtain ⟨u,m,c⟩ := a
    obtain ⟨v,n,t⟩ := b
    refine ⟨_, Submodule.add_mem _ m n, ?_⟩
    rw [add_sub_add_comm]
    exact add_mem c t
  | gen i hu m =>
    by_cases hi : i < I
    · exact ⟨_, stamps_mono (by gcongr) (m hi), by simp⟩
    exact ⟨0, Submodule.zero_mem _, by rw [sub_zero]; exact ball_anti (by omega) hu⟩

def Approximable (ι : PadicAlgCl p ≃+* ℂ) (s N : ℕ) [NeZero N] (u : Tagged) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ v ∈ stamps N (m^21), v-u ∈ ball ι s (m^20)

lemma approximable_of_cols {a : ℕ → ℂ}
    (h : ∀ᶠ m : ℕ in atTop,
      ∃ g ∈ columns N (m^21), ∀ x : ℕ, x ≡ 1 [MOD s] →
        ∀ n, ‖ι.symm (g x n - wanted a B x n)‖ ≤ (p.val : ℝ)⁻¹ ^ (m^20)) :
    Approximable ι s N (flag (2+12*B) (qd^B * PowerSeries.mk a)) := by
  filter_upwards [h] with m hh
  obtain ⟨g,hg,t⟩ := hh
  obtain ⟨v,hv,rfl⟩ := stamps_lift hg
  refine ⟨v,hv,fun x hx n => ?_⟩
  rw [Pi.sub_apply, map_sub, flag, map_smul]
  exact t x hx n

theorem affordable (h : Approximable ι s N u) (hu : u ∈ ball ι s 0) :
    ∃ A : ℕ, ∀ᶠ m : ℕ in atTop, 12 ≤ A*m ∧ Chain ι s N (A*m) (m^20) 1 u := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  have b1 := (hb b le_rfl).2
  let A := max (b^21) (2^20)
  have a : 2^20 ≤ A := le_max_right ..
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop b] with m hm
  have am : A ≤ A*m := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨(le_trans (by decide) a).trans am, ?_⟩
  have build {n} (hn : b ≤ n) (hm : n ≤ m) :
      ∃ v ∈ stamps N (n^21), v-u ∈ ball ι s (n^20) ∧
        Chain ι s N (A*m) (m^20) 1 v := by
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨v,mv,e⟩ := (hb b le_rfl).1
      refine ⟨v,mv,e,.gen 0 ?_ (fun _ => stamps_mono ?_ mv)⟩
      · simpa using add_mem (ball_anti (Nat.zero_le _) e) hu
      rw [add_zero, mul_one]
      exact (le_max_left ..).trans am
    | succ n hn ih =>
      obtain ⟨v,mv,e,c⟩ := ih (by omega)
      obtain ⟨w,mw,r⟩ := (hb (n+1) (by omega)).1
      refine ⟨w,mw,r,?_⟩
      rw [← sub_add_cancel w v]
      refine Chain.add (.gen (n^20) ?_ (fun _ => ?_)) c
      · simpa using sub_mem (ball_anti (show n^20 ≤ (n+1)^20 by gcongr; omega) r) e
      refine stamps_mono ?_ (Submodule.sub_mem _ mw (stamps_mono (by gcongr; omega) mv))
      calc
        _ = (n+1)^20 * (n+1) := pow_succ _ _
        _ ≤ (2*n)^20 * m := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hm
        _ ≤ _ := by
          rw [mul_pow, mul_right_comm]
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ a) (by omega)
  obtain ⟨v,_,e,c⟩ := build hm le_rfl
  rw [← sub_add_cancel u v]
  exact Chain.add (.gen (m^20) (by simpa using neg_mem e) (fun h => (lt_irrefl _ h).elim)) c

theorem approximations {f : Series} (hf : f ∈ integral)
    (h : Approximable ι s N (flag (2+12*B) f)) :
    ∀ᶠ m : ℕ in atTop, ∃ d, 2 * Module.finrank ℂ (stamps N d) ≤ m^64 ∧
      ∀ w : Word, w.deg ≤ 8*m^19 → ∃ v ∈ stamps N d, w.tag B f - v ∈ ball ι s (m^20) := by
  obtain ⟨A,hA⟩ := affordable h (integral_ball (flag_integral hf _))
  obtain ⟨C,hC⟩ := dim_stamps N
  filter_upwards [hA, eventually_ge_atTop (2*C*(A*9+1)^3), eventually_ge_atTop 1]
    with m hm hcost m1
  refine ⟨A*m*(8*m^19 + m^20), ?_, fun w hw => ?_⟩
  · have p : m^19 ≤ m^20 := Nat.pow_le_pow_right m1 (by decide)
    have q : A*m*(8*m^19 + m^20)+1 ≤ (A*9+1)*m^21 := calc
      _ ≤ A*m*(8*m^20 + m^20)+m^21 := by
        have h21 : 1 ≤ m^21 := one_le_pow₀ m1
        gcongr
      _ = _ := by ring
    refine (Nat.mul_le_mul_left 2 ((hC _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)))).trans ?_
    calc
      _ = m^63 * (2*C*(A*9+1)^3) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hcost).trans (pow_succ m 63).symm.le
  obtain ⟨v,mv,e⟩ := (hm.2.word w hm.1).output
  exact ⟨v, stamps_mono (by gcongr) mv, e⟩

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
