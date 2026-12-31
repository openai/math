module

public import OAI.NumberTheory.Langlands.LatticeModifications.DM
import OAI.NumberTheory.Langlands.Witt.Laurent.Order
import OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne.Matrix
import OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne.Solvable

/-!
# Dieudonné–Manin input for Paper 4

Final assembly, unconditional.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne
open _root_.OAI.NumberTheory.Langlands.Witt Witt.Laurent

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

def digits : Digits (Laurent p k) k where
  digit := Laurent.digit
  bounded := eventually_digit_zero
  realize d h := by
    obtain ⟨x,hx⟩ := Laurent.exists_digit (p := p) d h
    exact ⟨x,funext hx⟩
  inj _ _ e := ext_digit (congrFun e)
  zero := digit_zero
  sub := fil_sub_iff
  add := Fil.digit_add

def data (f : ℕ) (hf : 0 < f) :
    Data k (Laurent.frob ^ f).toRingHom (pu p k).val (p^f) where
  D := digits p k
  gt := one_lt_pow₀ (Fact.out : p.Prime).one_lt hf.ne'
  mul {x y i j u v} hx hy :=
    ⟨Fil.mul hx.1 hy.1, (Fil.digit_mul hx.1 hy.1).trans (congrArg₂ (· * ·) hx.2 hy.2)⟩
  zpow t x n := by
    rw [← Units.val_zpow_eq_zpow_val]
    exact digit_pz_mul _ _ _
  frob x n := by
    change ((Laurent.frob ^ f) x).digit n = x.digit n ^ (p^f)
    clear hf
    induction f with
    | zero => simp
    | succ f ih =>
      rw [pow_succ']
      change (Laurent.frob ((Laurent.frob ^ f) x)).digit n = _
      rw [digit_frob, ih, ← pow_mul, ← pow_succ]

public theorem proved : DM where
  normalize p _ k _ _ _ _ f hf X := matrix_form _ _ (data p k f hf).solvable X

end OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne
