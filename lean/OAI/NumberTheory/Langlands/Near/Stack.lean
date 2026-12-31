module

public import OAI.NumberTheory.Langlands.Near.Trail.Gust
import OAI.ArithmeticGeometry.Langlands.ExpEstimates

/-!
# Extending a weight-safe jet to all orders
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open FF NearDisc
open scoped Analysis.Langlands.MNA

/-- Exponential size limit, with allowed prefactor. -/
def Growth {M : Type} [Norm M] (R : ℝ) (f : ℕ → M) :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ i, ‖f i‖ ≤ b * R^i

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]

def fee (p : ℕ) [Fact p.Prime] (m : ℕ) := ‖(m : ℚ_[p])⁻¹‖

omit [Theory] in
lemma fee_one (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) : 1 ≤ fee p m := by
  rw [fee,norm_padic_inv_natCast p hm.ne']
  exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

structure Costs (t : Glass p I) (L : ℝ) : Prop where
  large : 1 ≤ L
  nonzero : t ≠ 0
  div (m : ℕ) : 0 < m → hue p I ^ m - 1 ∣ t
  gap (m : ℕ) : 0 < m → ∀ a : Glass p I,
    ‖a‖ ≤ L * fee p m * ‖(hue p I ^ m - 1) * a‖

namespace Trail

variable {H : Type} [Group H] [TopologicalSpace H]
  {T : Trail p n H} {u v : Bool} {K L : ℝ} {t : Glass p I} {d : ℕ}
  {X : Panel p n I H}

structure Stack (T : Trail p n H) (R : ℝ) (u v : Bool)
    (x : Mat n (Glass p I)) (f : ℕ → Panel p n I H) : Prop where
  jet i : T.Jet u v (i+1) (f i)
  center i : eye (f i) = x
  growth : Growth R f

namespace Rail

open Analysis.Langlands

variable (r : T.Rail I K) (c : Costs t L) (q : T.Quiet t d)
include r c q

private lemma extend {m : ℕ} (hm : 0 < m)
    (j : T.Jet u v m X) (e : eye X = t^d • 1) :
    ∃ Y : Panel p n I H, T.Jet u v (m+1) Y ∧ eye Y = t^d • 1 ∧ ‖Y‖ ≤ K*L*fee p m*‖X‖ := by
  have w := j.fixed
  rw [← wave_zero] at w
  obtain ⟨Y,b,f⟩ := w
  obtain ⟨a,ha⟩ := r.cleared q c.nonzero hm (c.div _ hm) j e b f
  obtain ⟨Z,g,_,z,j'⟩ := r.correct j.band b f ha
  have cost : 1 ≤ L*fee p m := one_le_mul_of_one_le_of_one_le c.large (fee_one p hm)
  have ib : ‖eye Y‖ ≤ ‖X‖ := (eye_le Y).trans (by
    rw [← r.iso b m,f]
    exact wave_le ..)
  have ab : ‖a‖ ≤ L * fee p m * ‖X‖ := by
    have cn := zero_le_one.trans cost
    refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
    apply (c.gap m hm (a i j)).trans
    rw [← ha] at ib
    exact mul_le_mul_of_nonneg_left ((MNA.entry_le _ i j).trans ib) cn
  refine ⟨_,j',by rw [map_sub,e,eye_climb hm,sub_zero], NA.sub_le ?_ ?_⟩
  · rw [mul_assoc K]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le r.gaps.large cost)
  · rw [r.iso g, mul_assoc K, mul_assoc K]
    exact z.trans (mul_le_mul_of_nonneg_left
      (max_le (le_mul_of_one_le_left (norm_nonneg _) cost) ab) r.pos.le)

theorem soar :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ u v, ∃ f : ℕ → Panel p n I H, T.Stack R u v (t^d • 1) f := by
  have rp : 1 ≤ (pExpRadius p)⁻¹ := ((one_lt_inv₀ (pExpRadius_pos p)).mpr
    (pExpRadius_lt_one p)).le
  have k := one_le_mul_of_one_le_of_one_le r.gaps.large c.large
  refine ⟨_,one_le_mul_of_one_le_of_one_le k rp,fun u v => ?_⟩
  let S i := {X : Panel p n I H // T.Jet u v (i+1) X ∧ eye X = t^d • 1}
  obtain ⟨x,j,e⟩ := r.start u v (t^d • 1)
  have step (i) (a : S i) :
      ∃ b : S (i+1), ‖b.val‖ ≤ K*L*fee p (i+1)*‖a.val‖ := by
    obtain ⟨y,b,g,h⟩ := extend r c q (Nat.succ_pos _) a.property.1 a.property.2
    exact ⟨⟨_,b,g⟩,h⟩
  choose w hw using step
  let z : ∀ i, S i := Nat.rec ⟨_,j,e⟩ w
  refine ⟨fun i => (z i).val,fun i => (z i).property.1,fun i => (z i).property.2,
    ‖x‖,norm_nonneg _,fun i => ?_⟩
  have kn := zero_le_one.trans k
  have size : ‖(z i).val‖ ≤ ‖x‖ * ((K*L)^i * fee p i.factorial) := by
    induction i with
    | zero =>
      change ‖x‖ ≤ _
      simp [fee]
    | succ i ih =>
      refine (hw i (z i)).trans ((mul_le_mul_of_nonneg_left ih
        (mul_nonneg kn (norm_nonneg _))).trans_eq ?_)
      rw [pow_succ,Nat.factorial_succ]
      simp only [fee,Nat.cast_mul,mul_inv_rev,norm_mul]
      ring
  refine size.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [mul_pow (K*L)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg kn _)
  cases i with
  | zero => simp [fee]
  | succ i => exact (pExpRadius_factorial p i).trans (pow_le_pow_right₀ rp i.le_succ)

end Rail
end Trail
end OAI.NumberTheory.Langlands.Near
