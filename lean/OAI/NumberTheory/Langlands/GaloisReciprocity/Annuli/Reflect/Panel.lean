module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect.Color
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Split

/-!
# Lift de Rham splitting from split frames to the disc
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect

open Disc Axle ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt Matrix Costume Paint
open scoped TensorProduct

variable {I : Type}[Fintype I][DecidableEq I] {k : ℕ}

private lemma assemble {R : Type}[CommRing R] {b t : R} (reg : IsRegular b) (assoc : Associated b t)
    (w : I → Fin (k + 1)) (X Y : Matrix I I R) (eq : X * Y = t ^ k •1)
    (col : ∀ i j, b ^ (w j).val ∣ X i j)
    (row : ∀ i j, b ^ (k - (w i).val) ∣ Y i j) :
    ∃ M : Change I R, X = M.val * diagonal (fun i => b ^ (w i).val) := by
  let D := diagonal (fun i => b ^ (w i).val)
  let E := diagonal (fun i => b ^ (k - (w i).val))
  obtain ⟨M, p⟩ : ∃ M, X = M * D := by
    choose m h using col
    refine ⟨Matrix.of m, Matrix.ext fun i j => ?_⟩
    rw [show D = _ from rfl, mul_diagonal, h, mul_comm]; rfl
  obtain ⟨N, q⟩ : ∃ N, Y = E * N := by
    choose m h using row
    refine ⟨Matrix.of m, Matrix.ext fun i j => ?_⟩
    rw [show E = _ from rfl, diagonal_mul, h]; rfl

  have de : D * E = b ^ k • 1 := by
    unfold D E
    rw [diagonal_mul_diagonal]
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst j
      have : (w i).val + (k - (w i).val) = k := by omega
      simp [← pow_add, this]
    · simp [h]
  obtain ⟨u, r⟩ := assoc.pow_pow (n := k)
  rw [p, q, _root_.mul_assoc, ← _root_.mul_assoc D, de, smul_mul_assoc, _root_.one_mul,
    mul_smul_comm, ← r, ← smul_smul] at eq
  have e : M * N = u.val • 1 :=
    Matrix.ext fun i j => (reg.pow k).left (congrArg (fun Z => Z i j) eq)
  have z : M * (u⁻¹.val • N) = 1 := by
    rw [mul_smul_comm, e, smul_smul, Units.inv_mul, one_smul]
  exact ⟨⟨_, _, z, mul_eq_one_comm.mp z⟩, p⟩

variable {p : ℕ}[Fact p.Prime][Theory]
variable {L : Type}[Field L][Algebra ℚ_[p] L]

abbrev Scene (p : ℕ)[Fact p.Prime] (L : Type)[Field L][Algebra ℚ_[p] L](a : ℕ) :=
  L⊗[ℚ_[p]] Pad p a

variable (p L) in
def glassBead (a : ℕ) : Scene p L a := dew ℚ_[p] L (bead p a)

variable (p L) in
def beadTower (a : ℕ) : Scene p L a := dew ℚ_[p] L (glassT p a)

variable {ρ : Gp p → Matrix I I L}

/-- Disc pivot for one direct frame. -/
structure Panel (F : DirectFrame k ρ) (a : ℕ) (w : I → Fin (k + 1)) where
  ref : Change I (Scene p L a)
  fixed : ∀ᶠ j in germ p, ref.val.map (dye L (stir a j)) = ref.val
  basis : Change I (Scene p L a)
  split : F.B.map (dye L (view p a)) * ref.val =
    basis.val * diagonal (fun i => glassBead p L a ^ (w i).val)

private lemma view_pair (F : DirectFrame k ρ) (a : ℕ) :
    F.B.map (dye L (view p a)) * F.D.map (dye L (view p a)) =
    beadTower p L a ^ k •1 := by
  have y : dye L (view p a) (tL p L) = beadTower p L a := by
    change dye L (view p a) ((1 : L)⊗ₜ axleT p) = _
    rw [dye_tmul, view_T]; rfl
  rw [← Matrix.map_mul, F.BD, send_scale, send_one, _root_.map_pow, y]

variable [Theta][Divisors]

private lemma assoc (a : ℕ) : Associated (glassBead p L a) (beadTower p L a) :=
  ((assoc_pin p a).trans (pin_t p a).symm).map (dew ℚ_[p] L)

variable [FiniteDimensional ℚ_[p] L]
variable [TLaws][PeriodRings][PeriodRingModel][PeriodRealization]

private lemma reflect {a : ℕ} (n : ℕ) (x : Scene p L a)
    (h : tDRPlusL p L ^ n ∣ dye L (glass p a) x) :
    glassBead p L a ^ n ∣ x := by
  rw [(assoc _).pow_pow.dvd_iff_dvd_left, beadTower, ← _root_.map_pow]
  exact dye_dvd (glass p a) _ _ (fun y => (pow_dvd p a y n).mp) x (by rw [_root_.map_pow]; exact h)

theorem panel [WittData] {w : I → Fin (k + 1)} (F : SplitFrame k w ρ) :
    ∀ᶠ a : ℕ in atTop, Nonempty (Panel F.toDirectFrame a w) := by
  filter_upwards [lift_pair F.P F.Q F.PQ, eventually_gt_atTop 0] with a ha pos
  obtain ⟨S, T, e, ep, eq, f⟩ := ha
  let X := F.B.map (dye L (view p a)) * S
  let Y := T * F.D.map (dye L (view p a))
  have r : X * Y = beadTower p L a ^ k •1 := by
    unfold X Y
    rw [_root_.mul_assoc, ← _root_.mul_assoc S, e, _root_.one_mul]
    exact view_pair F.toDirectFrame a
  have v (Z : Matrix I I (L⊗[ℚ_[p]] Poly p)) :
     (Z.map (dye L (view p a))).map (dye L (glass p a)) = Z.map (toDRPlusL p L) :=
     Matrix.ext fun _ _ => dye_pair _ _ _ (glass_view p a pos) _
  suffices col : ∀ i j, glassBead p L a ^ (w j).val ∣ X i j by
    have row (i j) : glassBead p L a ^ (k - (w i).val) ∣ Y i j := by
      apply reflect
      change _ ∣ Y.map (dye L (glass p a)) i j
      unfold Y
      rw [Matrix.map_mul, v, eq]
      exact F.row i j
    obtain ⟨M, m⟩ := assemble (dew_regular (bead_regular p a)) (assoc _) w X Y r col row
    exact ⟨⟨⟨_, _, e, mul_eq_one_comm.mp e⟩, f, M, m⟩⟩
  intro i j
  apply reflect
  change _ ∣ X.map (dye L (glass p a)) i j
  unfold X
  rw [Matrix.map_mul, v, ep]
  exact F.col i j

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect
