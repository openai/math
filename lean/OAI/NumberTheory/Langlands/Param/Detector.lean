module

public import OAI.NumberTheory.Langlands.ParamBlocks
public import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.FactorTwist

/-!
# Euler roots and detection for unitary parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (A : Param W) (h : ℕ)

theorem count_eulerRoots_sp (s : ℂ) :
    (A.sp h).eulerRoots.count ((q W : ℂ)^s) =
      ((1 : Param W).twist (-s - h/2)).mult A := by
  rw [count_eulerRoots, unramLine_q, kerPart_sp]
  exact ((mult_twist _ A (h/2)).symm.trans (by rw [twist_twist, sub_add_cancel])).symm

@[simp] theorem unitary_unramLine (z : ℂ) (hz : z ≠ 0) :
    (unramLine W z).Unitary ↔ ‖z‖ = 1 :=
  (simple_unramLine W hz).unitary_iff (g := (frob W)⁻¹)
    (by rw [time_eq, deg_inv, deg_frob]; simpa using
        (Real.log_pos (by exact_mod_cast (one_lt_q (W := W)) : 1 < (q W : ℝ))).ne')
    (by simp [roots_unramLine W hz])

namespace Unitary
variable {P Q : Param (W × SU2)} {A}

omit [WeilDegree W] in
theorem fixed (ha : A.Unitary) (S : Subgroup W) [S.Normal] : (A.fixed S).Unitary :=
  ha.of_le (A.fixed_le S)

theorem norm_eulerRoot_sp (ha : A.Unitary) {z : ℂ} (hz : z ∈ (A.sp h).eulerRoots) :
    ‖z‖ = (q W : ℝ) ^ (-(h : ℝ)/2) := by
  rw [eulerRoots, eulerPart_sp] at hz
  rw [(ha.fixed _).norm_root_twist _ hz, time_eq, deg_inv, deg_frob,
    Real.rpow_def_of_pos (by exact_mod_cast q_pos W)]
  congr 1
  simp
  ring

theorem norm_eulerRoot (hp : P.Unitary) {z : ℂ} (hz : z ∈ P.eulerRoots) :
    ∃ h : ℕ, ‖z‖ = (q W : ℝ) ^ (-(h : ℝ)/2) := by
  induction P using sp_induction with
  | zero => simp at hz
  | add X Y hx hy =>
    rw [unitary_add] at hp
    rw [eulerRoots_add, Multiset.mem_add] at hz
    exact hz.elim (hx hp.1) (hy hp.2)
  | sp A h _ =>
    rw [unitary_sp] at hp
    exact ⟨h, hp.norm_eulerRoot_sp _ hz⟩

theorem norm_eulerRoot_le (hp : P.Unitary) {z : ℂ} (hz : z ∈ P.eulerRoots) :
    ‖z‖ ≤ 1 := by
  obtain ⟨h, e⟩ := hp.norm_eulerRoot hz
  rw [e]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (one_lt_q (W := W)).le)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))

private theorem mult_kerPart_aux {B : Param W} (hb : B.Unitary) (hs : B.Simple)
    (ha : A.Unitary) (x : ℝ) (hn : x ≠ (h : ℝ)/2) :
    (A.twist x).mult (B.sp h).kerPart = 0 := by
  classical
  rw [kerPart_sp, ((simple_twist ..).mpr hs).mult, ite_eq_right]
  intro e
  have := hb.twist_re_inj hs.ne_zero ha e.symm
  exact hn (by simpa using this.symm)

/-- Detection from the kernel part; compares multiplicities of unitary blocks. -/
theorem mult_kerPart (hp : P.Unitary) (ha : A.Unitary) :
    (A.twist (h/2)).mult P.kerPart = (A.sp h).mult P := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy =>
    rw [unitary_add] at hp
    simp [hx hp.1, hy hp.2]
  | sp B j hs =>
    rw [unitary_sp] at hp
    rw [mult_sp, multSp_sp]
    split
    · subst j; rw [kerPart_sp, mult_twist]
    · rename_i hn
      have hne : (h : ℝ)/2 ≠ j/2 := by simpa [eq_comm] using hn
      rw [mult_zero]
      simpa using mult_kerPart_aux j hp hs ha _ hne

theorem kerPart_le_iff (hp : P.Unitary) (hq : Q.Unitary) :
    P.kerPart ≤ Q.kerPart ↔ P ≤ Q := by
  refine ⟨fun he => (le_iff_mult ..).mpr ?_, fun he => kerPart_monotone he⟩
  intro X
  by_cases hx : X ∈ P.factors
  · have hu := hp.of_le (le_of_mem_factors hx)
    obtain ⟨A, j, -, rfl⟩ := (simple_of_mem_factors hx).exists_sp
    rw [unitary_sp] at hu
    rw [← hp.mult_kerPart _ hu, ← hq.mult_kerPart _ hu]
    exact (le_iff_mult ..).mp he _
  · simp [(mult_eq_zero _).mpr hx]

theorem eq_of_kerPart (hp : P.Unitary) (hq : Q.Unitary)
    (he : P.kerPart = Q.kerPart) : P = Q :=
  le_antisymm ((hp.kerPart_le_iff hq).mp he.le) ((hq.kerPart_le_iff hp).mp he.ge)

theorem count_eulerRoots (hp : P.Unitary) :
    P.eulerRoots.count ((q W : ℂ)^(-(h : ℂ)/2)) = ((1 : Param W).sp h).mult P := by
  rw [Param.count_eulerRoots, unramLine_q, neg_div, neg_neg, hp.mult_kerPart h unitary_one]

theorem count_eulerRoots_zero (hp : P.Unitary) (s : ℂ)
    (hs : ∀ j : ℕ, s.re ≠ -(j : ℝ)/2) : P.eulerRoots.count ((q W : ℂ)^s) = 0 := by
  rw [Multiset.count_eq_zero]
  intro hm
  obtain ⟨j, e⟩ := hp.norm_eulerRoot hm
  rw [Complex.norm_natCast_cpow_of_pos (q_pos W)] at e
  have hq : 1 < (q W : ℝ) := by exact_mod_cast one_lt_q
  exact hs j ((Real.strictMono_rpow_of_base_gt_one hq).injective e)

/-- At any (possibly non-real) s on the h-th line. -/
theorem count_eulerRoots_on (hp : P.Unitary) (s : ℂ) (hs : s.re = -(h : ℝ)/2) :
    P.eulerRoots.count ((q W : ℂ)^s) = (((1 : Param W).twist (-s - h/2)).sp h).mult P := by
  have h0 : (-s - h/2).re = 0 := by simp [hs]; ring
  rw [Param.count_eulerRoots, unramLine_q,
      ← hp.mult_kerPart _ ((unitary_twist_of_re_zero _ h0).mpr unitary_one),
      twist_twist, sub_add_cancel]

open scoped ComplexConjugate

private theorem conj_q_real (x : ℝ) : conj ((q W : ℂ)^(x : ℂ)) = (q W : ℂ)^(x : ℂ) := by
  simpa only [Complex.ofReal_cpow (show 0 ≤ (q W : ℝ) from by positivity), Complex.ofReal_natCast]
    using Complex.conj_ofReal ((q W : ℝ)^x)

theorem eulerRoots_dual (hp : P.Unitary) :
    P.dual.eulerRoots = P.eulerRoots.map conj := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy =>
    rw [unitary_add] at hp
    simp [hx hp.1, hy hp.2]
  | sp A j _ =>
    rw [unitary_sp] at hp
    have he : conj ((q W : ℂ)^(-(j : ℂ)/2)) = (q W : ℂ)^(-(j : ℂ)/2) := by
      simpa using conj_q_real (W := W) (-(j : ℝ)/2)
    rw [dual_sp, eulerRoots_sp, eulerRoots_sp, fixed_dual, roots_dual_eq,
        (hp.fixed _).roots_inv]
    simp [he]

theorem count_eulerRoots_dual (hp : P.Unitary) (z : ℂ) :
    P.dual.eulerRoots.count (conj z) = P.eulerRoots.count z := by
  rw [hp.eulerRoots_dual]
  exact Multiset.count_map_eq_count' _ _ (starRingEnd ℂ).injective _

theorem count_eulerRoots_dual_real (hp : P.Unitary) (x : ℝ) :
    P.dual.eulerRoots.count ((q W : ℂ)^(x : ℂ)) = P.eulerRoots.count ((q W : ℂ)^(x : ℂ)) := by
  rw [← hp.count_eulerRoots_dual, conj_q_real]

theorem mult_kerPart_zero (hp : P.Unitary) (ha : A.Unitary) (x : ℝ)
    (hn : ∀ j : ℕ, x ≠ (j : ℝ)/2) : (A.twist x).mult P.kerPart = 0 := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy =>
    rw [unitary_add] at hp
    simp [hx hp.1, hy hp.2]
  | sp B j hs => exact mult_kerPart_aux j ((unitary_sp ..).mp hp) hs ha x (hn j)

/-- Successive-difference multiplicity formula for the Weil part. -/
theorem mult_weilPart (hp : P.Unitary) (ha : A.Unitary) :
    (A.twist (h/2)).mult P.weilPart =
      (A.twist (h/2+1)).mult P.weilPart + (A.sp h).mult P := by
  let X := (A.twist (h/2)).twist 1
  have hb : X.mult P.dual.kerPart.dual = 0 := by
    rw [← mult_dual, dual_dual]
    have ht : ∀ j : ℕ, -((h:ℝ)/2+1) ≠ j/2 := fun j =>
      ne_of_lt (lt_of_lt_of_le (neg_neg_of_pos (by positivity)) (by positivity))
    simpa only [X, twist_twist, dual_twist, Complex.ofReal_neg, Complex.ofReal_add,
        Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
      using hp.dual.mult_kerPart_zero ha.dual _ ht
  have he := congrArg X.mult P.weilPart_telescoping
  rw [mult_add, hb, add_zero, mult_add] at he
  unfold X at he
  rw [mult_twist, mult_twist, hp.mult_kerPart _ ha, twist_twist] at he
  exact he

theorem eq_of_weilPart (hp : P.Unitary) (hq : Q.Unitary)
    (he : P.weilPart = Q.weilPart) : P = Q := by
  apply ext_mult
  intro X
  by_cases hx : X ∈ P.factors ∨ X ∈ Q.factors
  · have hs := hx.elim simple_of_mem_factors simple_of_mem_factors
    have hu := hx.elim (fun h => hp.of_le (le_of_mem_factors h))
      (fun h => hq.of_le (le_of_mem_factors h))
    obtain ⟨A, j, -, rfl⟩ := hs.exists_sp
    rw [unitary_sp] at hu
    have h := hp.mult_weilPart j hu
    rw [he, hq.mult_weilPart j hu] at h
    exact add_left_cancel h.symm
  · obtain ⟨h₁, h₂⟩ := not_or.mp hx
    rw [(mult_eq_zero _).mpr h₁, (mult_eq_zero _).mpr h₂]

end Unitary
end OAI.NumberTheory.Langlands.Param
