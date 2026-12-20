module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter Real
open scoped Topology
namespace Thin


/-- No nontrivial small-coefficient average. -/
def Avoid {p : ℕ} (s : Finset (ZMod p)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
    (a : ZMod p) * x + b * y = (a+b) * z → x = y

private lemma map_lt {n d : ℕ} {x : Fin n → ℕ} (hx : ∀ i, x i < d) :
    Behrend.map d x < d ^ n := by
  induction n with
  | zero => rw [Behrend.map_zero, pow_zero]; exact Nat.zero_lt_one
  | succ n ih =>
    rw [Behrend.map_succ', pow_succ]
    calc
      _ < d + Behrend.map d (x ∘ Fin.succ) * d := by gcongr; exact hx 0
      _ = (Behrend.map d (x ∘ Fin.succ) + 1) * d := by ring
      _ ≤ _ := Nat.mul_le_mul_right d (ih (fun i => hx i.succ))

private lemma sphere_rigid {n d k a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d k) (hy : y ∈ Behrend.sphere n d k)
    (hz : z ∈ Behrend.sphere n d k)
    (he : a • x + b • y = (a+b) • z) :
    x = y := by
  have hs {v} (hv : v ∈ Behrend.sphere n d k) : ∑ i, (v i:ℝ)^2 = k := by
    exact_mod_cast (Finset.mem_filter.mp hv).2
  have hid (i) : (a:ℝ)*b * ((x i:ℝ) - y i)^2 =
      ((a:ℝ)+b)*a * (x i:ℝ)^2 + ((a:ℝ)+b)*b * (y i:ℝ)^2 -
        ((a:ℝ)+b)^2 * (z i:ℝ)^2 := by
    have hh : (a:ℝ) * x i + b * (y i:ℝ) = ((a:ℝ)+b) * z i := by
      exact_mod_cast congrFun he i
    linear_combination -congrArg (fun t : ℝ => t^2) hh
  have hsum : ∑ i, (a:ℝ)*b * ((x i:ℝ) - y i)^2 = 0 := by
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hs hx, hs hy, hs hz]
    ring
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hsum
    i (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hi).resolve_left (by positivity)))

private lemma behrend_aux (n d p : ℕ) (hp : (8*d)^n ≤ p) :
    ∃ s : Finset (ZMod p), Avoid s ∧ (d:ℝ)^n / (n * (d:ℝ)^2) ≤ s.card := by
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere n d
  let T := Behrend.sphere n d k
  let f (x : Fin n → ℕ) : ZMod p := Behrend.map (8*d) x
  have hd {x} (hx : x ∈ T) := Behrend.mem_box.mp (Behrend.sphere_subset_box hx)
  have hf : Set.InjOn f {x | ∀ i, x i < 8*d} := by
    intro x hx y hy h
    have hv := congrArg ZMod.val h
    simp only [f,
      ZMod.val_natCast_of_lt ((map_lt hx).trans_le hp),
      ZMod.val_natCast_of_lt ((map_lt hy).trans_le hp)] at hv
    exact Behrend.map_injOn hx hy hv
  refine ⟨T.image f, ?_, ?_⟩
  · intro x hx' y hy' z hz' a b ha hb hab he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    apply congrArg f
    apply sphere_rigid ha hb hx hy hz
    apply hf
    · intro i
      change a * x i + b * y i < _
      calc
        _ < a*d + b*d := add_lt_add
          (Nat.mul_lt_mul_of_pos_left (hd hx i) ha) (Nat.mul_lt_mul_of_pos_left (hd hy i) hb)
        _ ≤ _ := by rw [← add_mul]; gcongr
    · intro i
      exact (Nat.mul_lt_mul_of_pos_left (hd hz i) (Nat.add_pos_left ha b)).trans_le
        (Nat.mul_le_mul_right d hab)
    · simp only [f, map_add, map_nsmul, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
      exact he
  · have hf' : Set.InjOn f (T : Set _) := by
      apply hf.mono
      intro x hx i
      exact (hd hx i).trans_le (by omega)
    rw [Finset.card_image_of_injOn hf']
    push_cast at hk
    exact hk

/-- At any polynomial scale we have a prime cyclic group and a weighted-AP-free
set of density high enough that even `K` pair-extraction losses cost at most `X`. -/
lemma behrend (A K : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ (p : ℕ) (s : Finset (ZMod p)) (L : ℝ),
      p.Prime ∧ X^A < p ∧ Avoid s ∧ 0 ≤ L ∧ L^K ≤ X ∧
      (p:ℝ)^2 ≤ s.offDiag.card * L := by
  let r := 5*K+1
  let n := r * (A+3)
  have hr : 1 ≤ r := Nat.succ_pos _
  have hn : 3 ≤ n := by unfold n; nlinarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : Tendsto (fun X : ℝ => X ^ (r:ℝ)⁻¹) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  let C : ℝ := 2 * 8^n * n
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (2 * (n:ℝ))),
    ht.eventually (eventually_ge_atTop (32 * C^2))] with X hX hy hy'
  let y := X ^ (r:ℝ)⁻¹
  change _ ≤ y at hy
  change _ ≤ y at hy'
  have hyr : y^r = X := rpow_inv_natCast_pow (by linarith) (by omega)
  have hy1 : 1 ≤ y := one_le_rpow hX (by positivity)
  let d := ⌈y⌉₊
  have hd : y ≤ d := Nat.le_ceil _
  have hy0 : 0 < y := by linarith
  have hd' : (d:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hy0.le).le.trans (by linarith)
  have hd0 : (0:ℝ) < d := hy0.trans_le hd
  have : 0 < d := by exact_mod_cast hd0
  obtain ⟨p,hp,hp₁,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul ((8*d)^n) (by positivity)
  obtain ⟨s,hs,hcard⟩ := behrend_aux n d p hp₁.le
  refine ⟨p,s,y^5,hp,?_,hs,by positivity,?_,?_⟩
  · calc
      X^A ≤ X^(A+3) := by gcongr; omega
      _ = y^n := by rw [← hyr, ← pow_mul]
      _ ≤ (8 * (d:ℝ))^n := by gcongr; linarith
      _ < _ := by exact_mod_cast hp₁
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (Nat.le_succ _)).trans_eq hyr
  have hs2 : (2:ℝ) ≤ s.card := by
    apply le_trans _ hcard
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * n * (d:ℝ)^2 := by ring
      _ ≤ (d:ℝ) * d^2 := by gcongr; exact hy.trans hd
      _ = (d:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (hy1.trans hd) hn
  have hoff : (s.card:ℝ)^2 ≤ s.offDiag.card * 2 := by
    have : 2 ≤ s.card := by exact_mod_cast hs2
    rw [Finset.offDiag_card, Nat.cast_sub (by nlinarith), Nat.cast_mul]
    nlinarith only [hs2]
  have hp' : (p:ℝ) ≤ s.card * C * (2*y)^2 := calc
    _ ≤ 2 * (8 * (d:ℝ))^n := by exact_mod_cast hp₂
    _ = 2 * 8^n * (d:ℝ)^n := by rw [mul_pow]; ring
    _ ≤ 2 * 8^n * (s.card * (n * (d:ℝ)^2)) := by
      gcongr 1
      exact (div_le_iff₀ (by positivity)).mp hcard
    _ = s.card * C * (d:ℝ)^2 := by unfold C; ring
    _ ≤ _ := by unfold C; gcongr
  calc
    _ ≤ (s.card * C * (2*y)^2)^2 := by gcongr
    _ = (s.card:ℝ)^2 * (16*C^2) * y^4 := by ring
    _ ≤ s.offDiag.card * 2 * (16*C^2) * y^4 := by gcongr 2
    _ = s.offDiag.card * (32*C^2) * y^4 := by ring
    _ ≤ s.offDiag.card * y * y^4 := by gcongr 2
    _ = _ := by ring

end Thin

end OAI.NumberTheory.RankCircuits.Window
