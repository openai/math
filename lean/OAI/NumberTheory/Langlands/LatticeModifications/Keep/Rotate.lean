module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Cert
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist
import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-!
# Turning a comparison

Frobenius to an integral power respects all operations on
certificates; on residue pivots it causes a price scaling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "red" => (WittVector.constantCoeff : A →+* O)
local notation "inc" => algebraMap A R

open FieldSetup.Coil MeterTree

variable (k : ℤ)

private lemma red_zero (x : A) : red ((Witt.frob ^ k) x) = 0 ↔ red x = 0 := by
  rw [Witt.frob_zpow]
  exact (map_eq_zero_iff _ (RingEquiv.injective _))

private lemma red_log (x : A) :
    Real.log ‖red ((Witt.frob ^ k) x)‖ = (p.val : ℝ)^k * Real.log ‖red x‖ := by
  induction k using all_int with
  | h0 => simp
  | _ k =>
    rw [zpow_add, zpow_one]
    have nz : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    change Real.log ‖(red ((Witt.frob ^ k) x)) ^ p.val‖ = _ ↔ _
    rw [norm_pow, Real.log_pow, zpow_add₀ nz, zpow_one, mul_assoc, mul_right_inj' nz]

variable {X Y V W : Fr p ι} {a : ℚ}

private lemma turns_trims {i} (h : Trims i X Y) :
    Trims i (twist p k X) (twist p k Y) := by
  change Y.val.map (turn p k) = X.val.map (turn p k) * _
  rw [h, Matrix.map_mul]
  congr 1; ext i j : 1
  simp [trimMat, diagonal_apply, apply_ite (turn p k)]

private lemma turns_eq (m : Matrix ι ι A)
    (h : a • X.val = Y.val * m.map inc) :
    a • (twist p k X).val = (twist p k Y).val * (m.map (Witt.frob ^ k)).map inc := by
  have e := congrArg (fun M => M.map (turn p k)) h
  rw [Matrix.map_mul] at e
  have sm : (a • X.val).map (turn p k) = a • (twist p k X).val := by
    ext i j : 1
    exact map_rat_smul (turn p k) a (X.val i j)
  rw [← sm, e]
  refine congrArg ((twist p k Y).val * ·) ?_
  ext i j : 1; exact Witt.Frame.frob_zpow_algebraMap ..

private lemma turns_mate {d} (h : Mate d X Y) :
    Mate ((p.val : ℝ)^k * d) (twist p k X) (twist p k Y) := by
  simpa only [Mate, twist_subAt]

lemma Cert.rotate {d e r price} (c : Cert d e a X Y V W r price) :
    Cert ((p.val : ℝ)^k * d) ((p.val : ℝ)^k * e) a
      (twist p k X) (twist p k Y) (twist p k V) (twist p k W)
      r ((p.val : ℝ)^k * price) := by
  obtain ⟨_, _, _, _, m, x, y, v, w, f, h⟩ := c
  refine ⟨_, _, _, _, _, turns_mate k x, turns_mate k y, turns_mate k v,
    turns_mate k w, turns_eq k m f, ?_⟩
  rcases h with ⟨rfl, rfl, rfl, rfl⟩|⟨i, j, ti, tj, row, piv, rfl, rfl⟩
  · exact .inl ⟨rfl, mul_zero _, rfl, rfl⟩
  refine .inr ⟨i, j, turns_trims k ti, turns_trims k tj, ?_, ?_, rfl, ?_⟩
  · exact fun _ ne => (red_zero k _).mpr (row _ ne)
  · exact fun bad => piv ((red_zero k _).mp bad)
  · rw [mul_neg, ← red_log]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
