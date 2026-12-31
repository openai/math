module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Cyclo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Stage.Depth
public import OAI.NumberTheory.Langlands.Tower.Move
public import OAI.NumberTheory.Langlands.Tower.Jensen
import OAI.NumberTheory.Langlands.Tower.TiltOps
import OAI.NumberTheory.Langlands.Param.Seed

/-!
# A cyclotomic variation on a Jensen tower

If U is the lifted coordinate on the tower, send ε to ε * U ^ (p ^ j). Over
the terminals U sharp is close to 1; over the center it is ζ_m. This recipe
also drives our rational effectivity argument.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "F" => Tilt p (Cp p)
local notation "ε" => Subtype.val (Tilt.eps p)

open Tower

variable {S : Set (Cp p)} {T : Tower (Cp p) S}

theorem analytic_inv {f : T.X → F} (hf : T.TiltFn f) {a : F} {d r : ℝ}
    (ha : Depth p a d) (h : ∀ x, Deep p (f x - a) r) (hr : d < r) :
    T.TiltFn f⁻¹ := by
  let g x := (a - f x) * a⁻¹
  have hu : Param.Uniform T.tiltAlgebra := ⟨TiltFn.bdd, TiltFn.closed⟩
  have hlt : pRad p (r - d) < 1 := (pRad_lt_pRad.mpr (sub_pos.mpr hr)).trans_eq (pRad_zero _)
  have hg : T.TiltFn g := ((TiltFn.const _).sub hf).mul (.const _)
  have hgi : T.TiltFn (1 - g)⁻¹ := by
    apply hu.geom hg hlt
    intro x
    simpa only [div_eq_mul_inv, Deep, g] using (h x).symm.div ha.shallow
  refine (hgi.mul (.const a⁻¹)).congr fun x => ?_
  simp only [Pi.inv_apply, Pi.sub_apply, Pi.one_apply, g]
  rw [← mul_inv, sub_mul, mul_assoc, inv_mul_cancel₀ ha.ne_zero, mul_one, one_mul, sub_sub_cancel]

theorem cyclo_images {m j : ℕ} {d : ℝ} (hd : Depth p (ε - 1) d)
    (hg : Param.Generates (ε - 1))
    (hmj : m + 1 ≤ j) (hlt : d < (p : ℝ)^(j-(m+1)))
    (hT : ∀ x, Deep p (T.proj x - 1) ((p : ℝ)^(m+1))⁻¹)
    (hc : T.Coord) (hm : T.Moves) :
    ∃ y : T.X → F →+* F, (∀ a, T.TiltFn (fun x => y x a)) ∧ (∀ x a, ‖y x a‖ = ‖a‖) ∧
      (∀ x, FixConstants (y x)) ∧
      (∀ x, Deep p (y x ε - ε) ((p : ℝ)^(j-(m+1)))) ∧
      (∀ x, (y x (root p j)).sharp = zeta p j * T.proj x) := by
  obtain ⟨u, hu, _, hue⟩ := hc
  have hp := prime_pos p
  have hr : 0 < ((p : ℝ)^(m+1))⁻¹ := by positivity
  have hr' : ((p : ℝ)^(m+1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [real_prime p]))
  let f x := ε * (u x) ^ p^j - 1
  have hf : T.TiltFn f := ((TiltFn.const _).mul (hu.pow _)).sub (.const _)
  have hx (x) : Deep p (f x - (ε - 1)) ((p : ℝ)^(j-(m+1))) := by
    have hu1 : ‖u x‖ = 1 := by
      rw [← Tilt.norm_sharp, hue]
      exact depth_zero_iff.mp (depth_one.of_sub (hT x) hr)
    have hu2 := ((deep_sharp hu1.le hr').mp (by rw [hue]; exact hT x)).pow (p^j)
    rw [sub_pow_char_pow, one_pow, Nat.cast_pow] at hu2
    dsimp only [f]
    rw [sub_sub_sub_cancel_right, pow_sub₀ _ hp.ne' hmj]
    simpa only [mul_sub, mul_one, div_eq_mul_inv] using
      (deep_zero_iff.mpr eps_norm.le).mul_of_zero_left hu2
  have ht : ‖ε - 1‖ < 1 :=
    eps_deep.norm_le.trans_lt ((pRad_lt_pRad.mpr zero_lt_one).trans_eq (pRad_zero _))
  obtain ⟨y, hy, hyn, hyc, hye⟩ := hm hd.shallow.norm_pos ht hg hf
    (analytic_inv hf hd hx hlt) (c := fun _ => 1) ⟨1, zero_lt_one, fun _ => le_rfl⟩
    (fun x => by rw [Real.rpow_one, hd.norm_eq]; exact hd.of_sub (hx x) hlt)
  simp only [Real.rpow_one] at hyn
  refine ⟨y, hy, hyn, hyc, ?_, ?_⟩
  · intro x
    simpa only [← hye, map_sub, map_one, sub_sub_sub_cancel_right] using hx x
  · intro x
    rw [zeta, ← hue, ← map_mul]
    apply congrArg Tilt.sharp
    apply (powMulEquiv F (p^j)).injective
    simp only [powMulEquiv_apply]
    rw [← map_pow, mul_pow, root_pow]
    simpa [f] using hye x

public theorem denom_one_lt (s : Stage) : 1 < s.denom p := by
  have h₁ : 1 < p ^ s.m := one_lt_pow₀ (Fact.out : p.Prime).one_lt s.m_pos.ne'
  exact h₁.trans_le (Nat.le_mul_of_pos_right _ (pow_pos s.m_pos _))

theorem mass (s : Stage) :
    (s.denom p : ℝ)⁻¹ * ((s.contact : ℝ) + 1) + ((p : ℝ)^(s.m + 1))⁻¹ <
      ((p : ℝ)^s.m)⁻¹ := by
  have hp := prime_pos p
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hm8 : (2 : ℝ)^8 ≤ (s.m : ℝ)^8 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast s.m_ge) _
  have h : ((s.m : ℝ)^8 + 1) / (s.m : ℝ)^16 < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h' : (p : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (real_prime p)
  have h'' := (add_lt_add_of_lt_of_le h h').trans_eq (show (1 : ℝ)/2 + 1/2 = 1 by norm_num)
  simp only [Stage.denom, Stage.contact, Nat.cast_mul, Nat.cast_pow, pow_succ _ s.m, mul_inv]
  apply lt_of_eq_of_lt _ ((mul_lt_mul_of_pos_left h'' (inv_pos.mpr (pow_pos hp s.m))).trans_eq
    (mul_one _))
  ring

open Filter in
public theorem disc [MoveAPI] [JensenDisc] (hg : Param.Generates (ε - 1)) :
    ∃ m₀, ∀ s : Stage, m₀ ≤ s.m → ∀ j : ℕ, 2 * s.m ≤ j →
      ∃ (S : Set (Cp p)) (T : Tower (Cp p) S) (x : T.X) (U : Set T.X),
        IsCompact U ∧ T.HasJensen x U (s.denom p : ℝ)⁻¹ ∧
        T.proj x = zeta p s.m ∧ (∀ u ∈ U, Depth p (T.proj u - 1) s.contact) ∧
        ∃ y : T.X → F →+* F, (∀ a, T.TiltFn (fun x => y x a)) ∧
          (∀ x a, ‖y x a‖ = ‖a‖) ∧ (∀ x, FixConstants (y x)) ∧
          (∀ x, Deep p (y x ε - ε) ((p : ℝ)^(j-(s.m+1)))) ∧
          (∀ x, (y x (root p j)).sharp = zeta p j * T.proj x) := by
  have hp := prime_pos p
  have hp' : 1 < (p : ℝ) := by linarith [real_prime p]
  obtain ⟨d, hd⟩ := exists_depth p (eps_ne (p := p))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt d hp'
  refine ⟨k+1, ?_⟩
  intro s hs j hj
  let r := ((p : ℝ)^(s.m+1))⁻¹
  let r' := ((p : ℝ)^s.m)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r' ≤ (s.contact : ℝ) := by
    apply (inv_le_one_of_one_le₀ (one_le_pow₀ hp'.le)).trans
    exact_mod_cast (show 0 < s.contact from pow_pos s.m_pos 8)
  have hrr : r ≤ r' := by
    simpa only [r, r', one_div] using one_div_le_one_div_of_le (pow_pos hp s.m)
      (pow_le_pow_right₀ hp'.le (Nat.le_succ _))
  let S := {x : Cp p | Deep p (x - 1) r}
  have hc : IsClosed S := isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const
  have hb : ∀ x ∈ S, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
    intro x hx
    rw [depth_zero_iff.mp (depth_one.of_sub hx hr)]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨T, hu, hm⟩ := MoveAPI.region hc zero_lt_one hb
  obtain ⟨x, hx⟩ := T.proj_range.ge ((zeta_deep s.m).mono hrr)
  have hd' : 1 < (s.denom p : ℝ) := by exact_mod_cast denom_one_lt (p := p) s
  obtain ⟨U, hcU, ht, he⟩ := JensenDisc.exists_terminal hr hr'
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hd'⟩ (mass s) T x (hx.symm ▸ zeta_deep s.m)
  exact ⟨_, T, x, U, hcU, he, hx, ht, cyclo_images hd hg (by omega)
    (hk.trans_le (pow_le_pow_right₀ hp'.le (by omega))) (T.projects) hu hm⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
