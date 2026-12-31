module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Cross
public import OAI.NumberTheory.Langlands.Fr.Trace

/-!
# Certifying a meter link at unturned phases

The links here only need two possible certificates:
zero fee and nested lattices (rank zero); or each trim is by the
exposed column with square map having one residue pivot, giving a
valuation fee (rank one). We can independently reframe the two rows,
provided the rational comparison scalar is adjusted.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "red" => (WittVector.constantCoeff : A →+* O)
local notation "inc" => algebraMap A R

open MeterTree

def Cert (d e : ℝ) (a : ℚ) (X Y V W : Fr p ι) (r : ℕ) (price : ℝ) : Prop :=
  ∃ (C H C' H' : Fr p ι) (m : Matrix ι ι A),
    Mate d X C ∧ Mate d Y H ∧ Mate e V C' ∧ Mate e W H' ∧
    a • C.val = H'.val * m.map inc ∧ (
      (r = 0 ∧ price = 0 ∧ C' = C ∧ H' = H) ∨
      ∃ i j, Trims i C C' ∧ Trims j H' H ∧
        (∀ k, k ≠ i → red (m j k) = 0) ∧ red (m j i) ≠ 0 ∧
        r = 1 ∧ price = -Real.log ‖red (m j i)‖)

variable {d e : ℝ} {a : ℚ} {X Y V W : Fr p ι} {r : ℕ} {price : ℝ}

lemma Cert.adjust (c : Cert d e a X Y V W r price) {X' Y' V' W'}
    (hx : Mate d X' X) (hy : Mate d Y' Y) (hv : Mate e V' V) (hw : Mate e W' W) :
    Cert d e a X' Y' V' W' r price := by
  obtain ⟨_, _, _, _, _, cx, cy, cv, cw, h⟩ := c
  exact ⟨_, _, _, _, _, hx.trans cx, hy.trans cy, hv.trans cv, hw.trans cw, h⟩

private lemma trims_left {i : ι} (h : Trims i X Y) (g) : Trims i (g * X) (g * Y) := by
  rw [Trims, Units.val_mul, Units.val_mul, mul_assoc, h]

lemma Cert.prefixing (c : Cert d e a X Y V W r price)
    (f g : Fr p ι) (b : ℚ) (h : b • f.val = a • g.val) :
    Cert d e b (f * X) (g * Y) (f * V) (g * W) r price := by
  obtain ⟨C, H, C', H', m, cx, cy, cv, cw, ce, cs⟩ := c
  refine ⟨_, _, _, _, m, cx.left f, cy.left g, cv.left f, cw.left g, ?_, ?_⟩
  · rw [Units.val_mul, ← smul_mul_assoc, h, smul_mul_assoc, ← mul_smul_comm, ce,
      Units.val_mul, mul_assoc]
  · rcases cs with ⟨rfl, rfl, rfl, rfl⟩|⟨i, j, ci, cj, t⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨i, j, trims_left ci _, trims_left cj _, t⟩

private def vacant (X : Fr p ι) : Gallery (columnsOf X) (columnsOf X) 0 where
  map := 0
  onto := fun _ => ⟨0, Subsingleton.elim ..⟩
  le := le_rfl
  ker x := ⟨fun _ => x.property, fun _ => rfl⟩

lemma Cert.link (c : Cert d e a X Y V W r price) : Link d e a X Y V W r price := by
  obtain ⟨C, H, C', H', m, cx, cy, cv, cw, ce, cs⟩ := c
  refine ⟨C, H, C', H', ?_, cx, cy, cv, cw⟩
  rcases cs with ⟨rfl, rfl, rfl, rfl⟩|⟨i, j, ci, cj, row, piv, rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨_, x, rfl⟩
      exact ⟨_, (cols_post ce x).symm⟩
    · exact ⟨vacant _, vacant _, 1, fun _ => Subsingleton.elim .., by simp, by simp⟩
  exact ci.square cj m ce row piv

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
