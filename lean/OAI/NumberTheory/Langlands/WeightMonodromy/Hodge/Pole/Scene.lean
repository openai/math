module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Run
public import OAI.NumberTheory.Langlands.Tower.Move
public import OAI.ArithmeticGeometry.Langlands.Adic.Motion
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Disc
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Detect
import OAI.NumberTheory.Langlands.Param.Generates

/-!
# Constructing cyclotomic scenes
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "F" => Tilt p (Cp p)
local notation "ε" => Subtype.val (Tilt.eps p)

open Adic Tower

variable [Motion]

theorem match_of_root (d : Drift p) (x : d.T.X) (hy : ∀ a, ‖d.y x a‖ = ‖a‖)
    (j c : ℕ) (hj : 1 ≤ j) (hc : zeta p 1 ^ c = zeta p 1)
    (D : ℝ) (hD : 2 + 2*j ≤ D)
    (h : Deep p ((d.y x (root p j)).sharp - zeta p j ^ c) D) :
    ∃ g, d.Match x 0 g D ∧ Deep p (cycloQ ℚ_[p] p g - c) j := by
  obtain ⟨g, hg⟩ := Motion.nearest (d.y x) hy (geo _ hj hc (by linarith) h)
  refine ⟨g, ⟨by simpa using hy, by simpa using hg⟩, detect g _ _ ?_⟩
  let q : Polynomial ℚ_[p] := .X ^ p ^ j - Polynomial.C 1
  have hp := pow_pos (Fact.out : p.Prime).pos j
  have hq : q.Monic := Polynomial.monic_X_pow_sub_C _ hp.ne'
  have hqr : Polynomial.aeval (zeta p j) q = 0 := by simp [q, (zeta_prim (p := p) j).pow_eq_one]
  have hd : (minpoly ℚ_[p] (zeta p j)).natDegree ≤ p^j :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hqr) hq.ne_zero).trans
      Polynomial.natDegree_X_pow_sub_C.le
  have hm := hg.small (root p j) (norm_root j).le j ⟨q, hq, hqr⟩ hd
  exact (hm.symm.mono (by linarith)).trans (h.mono (by linarith))

theorem match_terminal (d : Drift p) (x : d.T.X) (hy : ∀ a, ‖d.y x a‖ = ‖a‖)
    (j : ℕ) (hj : 1 ≤ j) (D : ℝ) (hD : 2 + 2*j ≤ D)
    (he : (d.y x (root p j)).sharp = zeta p j * d.T.proj x)
    (hz : Depth p (d.T.proj x - 1) D) :
    ∃ g, d.Match x 0 g D ∧ Deep p (cycloQ ℚ_[p] p g - 1) j := by
  simpa only [Nat.cast_one] using match_of_root d x hy j 1 hj (pow_one _) D hD (by
    rw [he, pow_one]
    simpa only [mul_sub, mul_one] using
      (deep_zero_iff.mpr (norm_zeta j).le).mul_of_zero_left hz.deep)

theorem match_center (d : Drift p) (x : d.T.X) (hy : ∀ a, ‖d.y x a‖ = ‖a‖)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (D : ℝ) (hD : 2 + 2*(m+n : ℝ) ≤ D)
    (he : (d.y x (root p (m+n))).sharp = zeta p (m+n) * d.T.proj x)
    (hz : d.T.proj x = zeta p m) :
    ∃ g, d.Match x 0 g D ∧ Depth p (cycloQ ℚ_[p] p g - 1) n := by
  have hc : zeta p 1 ^ (1 + p ^ n) = zeta p 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_one, pow_add, pow_mul, (zeta_prim 1).pow_eq_one, one_pow, mul_one]
  obtain ⟨g, hg, hd⟩ := match_of_root d x hy (m+n) _ (by omega) hc D (by simpa using hD) (by
    rw [he, hz, pow_add, pow_one, zeta_add_pow, sub_self]; exact deep_zero)
  refine ⟨g, hg, ?_⟩
  have hp : Depth p (p : ℚ_[p]) 1 := by
    rw [Depth, Padic.norm_p, pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one]
  have hpn : Depth p ((p : ℚ_[p]) ^ n) n := by simpa using hp.pow n
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ← sub_sub] at hd
  exact hpn.of_sub hd (by exact_mod_cast Nat.lt_add_of_pos_left hm)

open Filter in
public theorem sceneAPI [MoveAPI] [JensenDisc] : SceneAPI := by
  constructor
  intro p _ J hJ
  obtain ⟨m₀, hd⟩ := disc (Param.generates_eps_sub_one p)
  filter_upwards [eventually_ge_atTop m₀, eventually_ge_atTop (2*J+2)] with m hm hm' s rfl
  have hp := (Fact.out : p.Prime).one_lt
  have hmpos := s.m_pos
  let j := J * s.m
  have hj : 2*s.m ≤ j := Nat.mul_le_mul_right _ hJ
  obtain ⟨S, T, c, U, hU, he, hc, hz, y, hya, hyn, hyf, hys, hye⟩ := hd s hm j hj
  let d : Drift p := {
    S, T, y
    int := fun x a ha => (hyn x a).le.trans ha
    fixed := fun x a n hn ha => hyf x a _ (one_lt_pow₀ hp hn.ne') ha
    analytic := fun b _ => hya b 0 }
  let D := (s.contact : ℝ)
  have hD : 2 + 2 * j ≤ D := by
    have : 2 + 2 * j ≤ s.contact :=
      calc
        _ ≤ s.m ^ 2 := by dsimp [j]; nlinarith
        _ ≤ s.m ^ 8 := Nat.pow_le_pow_right hmpos (by decide)
    unfold D; exact_mod_cast this
  let n := (J-1) * s.m
  have hn : 0 < n := Nat.mul_pos (by omega) hmpos
  have hjn : s.m + n = j := by unfold n j; rw [Nat.sub_mul, one_mul]; omega
  obtain ⟨gc, hgc, hdp⟩ := match_center d c (hyn c) s.m n hmpos hn D
    (by rwa [← Nat.cast_add, hjn]) (by rw [hjn]; exact hye c) hc
  choose gt hgt htd using fun x : U =>
    match_terminal d x (hyn x) j (by omega) D hD (hye x) (hz x x.property)
  let t : d.Trial := ⟨c, U, s.denom p, denom_one_lt s, hU, he, D, by linarith, 0, 0,
    gc, gt, hgc, hgt⟩
  refine ⟨d, t, rfl, rfl, rfl, rfl, hyn, hya, hys, ?_, ?_⟩
  · have heq : (n : ℝ) = (J-1 : ℝ) * s.m := by
      simp [n, Nat.cast_sub (by omega : 1 ≤ J)]
    exact heq ▸ hdp
  · intro x
    rw [← Nat.cast_mul]
    exact htd x

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
