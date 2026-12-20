module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Calm
public import OAI.NumberTheory.RankCircuits.XL.North.Chill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

variable {x y : QL q} {m n : ℕ}

def Low (n : ℕ) (x : QL q) := ‖x‖ ≤ ‖(q.val : QL q)‖ ^ n

lemma low_zero : Low n (0 : QL q) := by
  unfold Low; rw [norm_zero]; exact pow_nonneg (norm_nonneg _) _

lemma low_base : Low 0 x ↔ ‖x‖ ≤ 1 := by rw [Low,pow_zero]

lemma low_bdd : Low 0 x ↔ (spray q).Bdd x := by rw [low_base,spray_bdd]

lemma low_nat (j : ℕ) : Low 0 (j : QL q) := low_bdd.mpr ((spray q).bdd_natCast _)

lemma low_num (j : ℕ) [j.AtLeastTwo] : Low 0 (ofNat(j) : QL q) := low_nat j

namespace Low

lemma down (hx : Low n x) (h : m ≤ n) : Low m x :=
  le_trans hx (pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt_one q).le h)

lemma add (hx : Low n x) (hy : Low n y) : Low n (x+y) :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma sub (hx : Low n x) (hy : Low n y) : Low n (x-y) := sub_bound hx hy

lemma neg (hx : Low n x) : Low n (-x) := by rwa [Low,norm_neg]

lemma mul (hx : Low m x) (hy : Low n y) : Low (m+n) (x*y) := by
  rw [Low,norm_mul,pow_add]
  exact mul_le_mul hx hy (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

lemma right (hx : Low m x) (hy : Low n y) : Low n (x*y) := (hx.mul hy).down (by omega)

lemma pow (hx : Low m x) (j : ℕ) : Low (m*j) (x^j) := by
  rw [Low,norm_pow,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

end Low

lemma low_succ : Low (n+1) x ↔ Low n (x/(q.val : QL q)) := by
  rw [Low,Low,norm_div,div_le_iff₀ (norm_p_pos q),pow_succ]

lemma low_shift : Low n x ↔ ‖(q.val : QL q)⁻¹^n * x‖ ≤ 1 := by
  rw [Low,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_le_iff₀ (pow_pos (norm_p_pos q) _),mul_one]

lemma Still.low (hx : Still x) (hs : (spray q).Res x 0) : Low 1 x := by
  rw [Low,pow_one]
  exact unram_bound hx (spray_zero.mp hs)

lemma Still.approximate (hx : Still x) (hb : Low 0 x)
    (hf : Low n (frob q x - x)) :
    ∃ z : ℕ, Low n (x - (z : QL q)) := by
  induction n generalizing x with
  | zero => exact ⟨0,by simpa⟩
  | succ n ih =>
    have hn : ‖frob q x - x‖ < 1 := lt_of_le_of_lt hf
      (pow_lt_one₀ (norm_nonneg _) (norm_p_lt_one q) (Nat.succ_ne_zero n))
    obtain ⟨a,ha⟩ := (pow_fixed_iff (q := q) (kL q) (small q x)).mp
      (by rw [← small_frob]; exact small_of_close q hn)
    have hc : ‖x - (a.val : QL q)‖ < 1 := by
      rw [← small_eq_iff q (low_base.mp hb) (low_base.mp (low_nat _)),
        small_natCast,← ha,← map_natCast (surf q (kL q)), ZMod.natCast_zmod_val]
    have hs : Still (x - (a.val : QL q)) :=
      fun g hg => by rw [map_sub,hx g hg,map_natCast]
    have he := hs.low (spray_zero.mpr hc)
    obtain ⟨z,hz⟩ := ih (x := (x - (a.val : QL q))/(q.val : QL q))
      (fun g hg => by rw [map_div₀,hs g hg,map_natCast])
      (low_succ.mp he)
      (by rw [map_div₀,map_sub,map_natCast,map_natCast,← sub_div,sub_sub_sub_cancel_right]
          exact low_succ.mp hf)
    refine ⟨a.val + z*q.val, low_succ.mpr ?_⟩
    rwa [Nat.cast_add,Nat.cast_mul,← sub_sub,sub_div,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)]

lemma Still.finite_band {r : ℝ} (hr : 0 < r) :
    (Set.image (fun x : QL q => ‖x‖) {x | Still x ∧ r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).Finite := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hr (norm_p_lt_one q)
  let f (n : ℤ) := ‖(q.val : QL q)‖ ^ n
  have hf : StrictAnti f := zpow_right_strictAnti₀ (norm_p_pos q) (norm_p_lt_one q)
  apply ((Set.finite_Ico 0 (N:ℤ)).image f).subset
  rintro _ ⟨x,⟨hx,h₁,h₂⟩,rfl⟩
  obtain ⟨n,hn⟩ := unram_zpow (norm_pos_iff.mp (hr.trans_le h₁)) hx
  change ‖x‖ = f n at hn
  have n0 : 0 ≤ n := by
    have : f n ≤ f 0 := by rw [← hn]; simpa [f]
    exact le_of_not_gt (fun e => this.not_gt (hf e))
  have nb : n < N := by
    have : f N < f n := by rw [← hn]; exact lt_of_lt_of_le (by simpa [f]) h₁
    exact lt_of_not_ge (fun e => this.not_ge (hf.antitone e))
  exact ⟨n,⟨n0,nb⟩,hn.symm⟩

lemma still_coord (a : ℤ_[q]) : Still (algebraMap _ (QL q) a) := by
  intro g _
  rw [IsScalarTower.algebraMap_eq ℤ_[q] ℚ_[q] (QL q),RingHom.comp_apply,g.commutes]

end OAI.NumberTheory.RankCircuits.XL.Reef
