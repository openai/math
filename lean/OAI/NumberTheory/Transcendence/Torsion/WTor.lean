module

public import OAI.NumberTheory.Transcendence.Torsion.Summand
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Lift

/-!
# Torsion label nets in a summand

`Summand.net`: any label in `W.tor` can be changed by O(1/q) within
the summand to a label killed by q. We give explicit bounds via
`mvMass` (a crude Lipschitz constant of multiplication by an integer
matrix). We also provide `IsLift` (rounded label lifts) inside W.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open MumfordTate.L

section

variable {m n : Type*} [Fintype m] [Fintype n]

def mvMass (A : Matrix m n ℤ) := 1 + ∑ i, ∑ j, (A i j).natAbs

lemma mvMass_pos (A : Matrix m n ℤ) : 0 < mvMass A := by unfold mvMass; positivity

lemma mvMass_bound (A : Matrix m n ℤ) (i : m) :
    ∑ j, ‖A i j‖ ≤ (mvMass A : ℝ) := by
  let row k := ∑ j, (A k j).natAbs
  have h : row i ≤ mvMass A :=
    (Finset.single_le_sum (f := row) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left ..)
  have hr : (row i : ℝ) ≤ (mvMass A : ℝ) := by exact_mod_cast h
  simpa [row, Int.norm_eq_abs] using hr

lemma norm_mv_le {M : Type*} [SeminormedAddCommGroup M]
    (A : Matrix m n ℤ) (x : n → M) :
    ‖mv A x‖ ≤ (mvMass A : ℝ) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mvMass_bound A i) (norm_nonneg x)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ =>
    (norm_zsmul_le ..).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)))

lemma isLift_mv (A : Matrix m n ℤ) {q : ℕ} {x : n → QZ} {d : n → ℚ}
    (h : ∀ j, IsLift 1 q (x j) (d j)) (i : m) :
    IsLift (mvMass A) q (mv A x i) (mv A d i) := by
  refine (IsLift.sum (fun j _ => (h j).zsmul (A i j))).mono ?_
  simpa using mvMass_bound A i

end

namespace Summand

variable {n : Type*} [DecidableEq n] [Fintype n]
variable (W : Summand n)

/-- Bound for both lifts and the torsion label net. -/
def cost := mvMass W.incl

lemma cost_pos : 0 < W.cost := mvMass_pos W.incl

lemma lift (q : ℕ) {x : n → QZ} (hx : x ∈ W.tor) :
    ∃ d ∈ W.over ℚ, ∀ i, IsLift W.cost q (x i) (d i) := by
  obtain ⟨y, rfl⟩ := W.mem_iff_exists.mp hx
  exact ⟨_, W.mem_incl (pick q ∘ y), isLift_mv W.incl (fun _ => isLift_pick q _)⟩

lemma exact_lift {x : n → QZ} (hx : x ∈ W.tor) :
    ∃ d ∈ W.over ℚ, QZ.mk ∘ d = x ∧ ‖d‖ ≤ (W.cost : ℝ) := by
  obtain ⟨d, hd, hi⟩ := W.lift 0 hx
  exact ⟨d, hd, funext (fun i => (hi i).exact' rfl),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => (hi i).bound)⟩

lemma net {x : n → QZ} (hx : x ∈ W.tor) {q : ℕ} (hq : 0 < q) :
    ∃ d ∈ W.over ℚ, ‖d‖ ≤ (W.cost : ℝ) / q ∧ q • (x - QZ.mk ∘ d) = 0 := by
  obtain ⟨d, hd, hd', hn⟩ := W.exact_lift (show q • x ∈ W.tor from nsmul_mem hx q)
  refine ⟨_, (W.over ℚ).smul_mem (q:ℚ)⁻¹ hd, ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, div_eq_inv_mul,
      ← Rat.norm_cast_real (q:ℚ), Rat.cast_natCast, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm d i).trans hn) (by positivity)
  · rw [smul_sub, sub_eq_zero, ← hd']
    ext i
    simp [← map_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (show (q:ℚ) ≠ 0 by positivity)]

/-- q-torsion via reduction coordinates. -/
def torEquiv (q : ℕ) [NeZero q] :
    (W.over (ZMod q)) ≃ {x : n → QZ // x ∈ W.tor ∧ q • x = 0} :=
  Equiv.ofBijective (fun x => ⟨QZ.ofZMod q ∘ x.val,
    (W.mem_tor_ofZMod _).mpr x.property, QZ.nsmul_ofZMod_vec _⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (funext (fun i =>
          QZ.injective_ofZMod q (congrFun (congrArg Subtype.val h) i)))
      · rintro ⟨y, hy, hq⟩
        obtain ⟨x, rfl⟩ := QZ.exists_ofZMod_vec hq
        exact ⟨⟨x, (W.mem_tor_ofZMod x).mp hy⟩, rfl⟩)

lemma card_tor (q : ℕ) [NeZero q] :
    Nat.card {x : n → QZ // x ∈ W.tor ∧ q • x = 0} = q ^ W.s.card := by
  rw [← Nat.card_congr (W.torEquiv q), W.card_over, Nat.card_eq_fintype_card, ZMod.card]

end Summand
end OAI.NumberTheory.Transcendence
