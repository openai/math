module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Jets
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.RegularDerivation
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Sections
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# A nowhere-vanishing vector field on the cubic

Take δx=2y, so δy=3x²+a. The derivation is filtered of degree +1
for the pole filtration at the origin. By `regular_of_filtered`, it is
regular at every place. Nonvanishing is immediate off the origin by
smoothness, and at the origin follows from the drop of order from x to δx.

For existence, uses the derivation tool from `Transcendence.Shared.FieldDerivation`
(also following a couple of lines of its usage in that file).
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

private def Bound (O : Place F) (δ : Derivation K F F) (n : ℕ) (f : F) : Prop :=
  Below O n f ∧ Below O (n+1) (δ f)

variable {O : Place F} {δ : Derivation K F F}

private theorem Bound.mul {n m : ℕ} {f g : F}
    (hf : Bound O δ n f) (hg : Bound O δ m g) : Bound O δ (n+m) (f*g) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
  exact (hf.1.mul hg.2).add ((hg.1.mul hf.2).mono (by omega))

private theorem Bound.pow {n : ℕ} {f : F} (hf : Bound O δ n f) (d : ℕ) :
    Bound O δ (d*n) (f^d) := by
  induction d with
  | zero =>
    rw [zero_mul, pow_zero]
    exact ⟨Leading.one.toBelow, by rw [δ.map_one_eq_zero]; exact .zero⟩
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hf

private theorem bound_term {x y : F} (hx : Bound O δ 2 x) (hy : Bound O δ 3 y)
    (j : ℕ) (v : Valid 1 j) : Bound O δ j (term 1 j x y) := by
  have := v.resolve_left (by decide)
  rw [term, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  split
  · simpa only [show j/2*2 = j by omega] using hx.pow (j/2)
  · simpa only [show (j-3)/2*2+3 = j by omega] using (hx.pow ((j-3)/2)).mul hy

variable [RiemannRochBounds] [IsCurve F]

private theorem live (s : CubicChart O) (dx : δ s.x = C 2 * s.y)
    (dy : δ s.y = C 3 * s.x^2 + C s.a) (P : Place F) : Live δ P := by
  have lead : Leading O 3 (δ s.x) := by rw [dx]; exact s.leading_y.cmul (by norm_num)
  have bx : Bound O δ 2 s.x := ⟨s.leading_x.toBelow, lead.toBelow⟩
  have by' : Bound O δ 3 s.y := ⟨s.leading_y.toBelow, by
    rw [dy]; exact ((s.leading_x.pow 2).toBelow.cmul 3).add (.const _)⟩
  have filtered {n f} (hf : Below O n f) : Below O (n+1) (δ f) := by
    let S := Submodule.comap δ.toLinearMap (space (Finsupp.single O (↑(n+1 : ℕ))))
    refine below_iff.mpr (s.model.spans S ?_ hf)
    intro j le v
    exact below_iff.mp ((bound_term bx by' j v).2.mono (Nat.succ_le_succ le))
  have reg {z} (hz : P.Reg z) := regular_of_filtered filtered hz
  by_cases p : P = O
  · subst P
    exact ⟨reg, s.x, lead.ne, by rw [lead.ord, s.leading_x.ord]; decide⟩
  have rx := s.leading_x.reg p
  have ry := s.leading_y.reg p
  by_cases y : P.res s.y = 0
  · apply Live.of_unit reg ry
    have r3 := P.reg_algebraMap 3
    have r2 := P.reg_pow rx 2
    rw [dy, P.res_add (P.reg_mul r3 r2) (P.reg_algebraMap _), P.res_mul r3 r2,
      P.res_pow, P.res_algebraMap, P.res_algebraMap]
    exact s.simple_root p y
  · apply Live.of_unit reg rx
    rw [dx, P.res_mul (P.reg_algebraMap _) ry, P.res_algebraMap]
    exact mul_ne_zero (by norm_num) y

open OAI.NumberTheory.Transcendence.FieldDerivation in
/-- In genus one there is a vector field regular and nonvanishing everywhere. -/
public theorem exists_velocity (hg : genus F = 1) :
    ∃ δ : Derivation K F F, ∀ P, Live δ P := by
  obtain ⟨O⟩ := nonempty_place F
  obtain ⟨s⟩ := exists_chart hg O
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ai : AlgebraicIndependent K (fun _ : Unit => s.x) :=
    algebraicIndependent_unique_type_iff.mpr (s.leading_x.nonconstant (by decide)).transcendental
  obtain ⟨δ, hδ⟩ := derivation_of_independent ai (fun _ => C 2 * s.y)
  have dx : δ s.x = C 2 * s.y := hδ ()
  refine ⟨δ, live s dx ?_⟩
  have eq := congrArg δ s.equation
  rw [δ.leibniz_pow, map_add, map_add, δ.leibniz_pow, δ.leibniz, dx,
    δ.map_algebraMap, δ.map_algebraMap] at eq
  simp only [smul_eq_mul, nsmul_eq_mul, map_ofNat, Nat.cast_ofNat] at eq
  rw [map_ofNat]
  apply mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by norm_num) s.leading_y.ne)
  linear_combination eq

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
