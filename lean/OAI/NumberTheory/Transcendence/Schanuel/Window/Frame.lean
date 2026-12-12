module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Scan
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorMaps

/-!
# Framing a scan

`scan_pack`, `scan_repeat`, `scan_run` (passive factor).
Also `dftGate` to move from samples to modes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation Circuit Matrix
open scoped Kronecker

variable {ι : Type}

section

variable {w : ThermalScale ι}
  (n : ι → ℕ) [∀ i, NeZero (n i)]

def dftGate : (rackP n : ThermalReg w) ⇝ rackP n :=
  MatrixIso.unitary _ _ (fun i => dft_mul_conjTranspose (n i))

lemma dftGate_mat (i : ι) : (dftGate (w := w) n).mat i = dft (n i) := rfl

lemma dftGate_back (i : ι) : (dftGate (w := w) n).back i = (dft (n i))ᴴ := rfl

private lemma frame_mat (A B X Y : ThermalReg w) (M : Mats B.toFrame A) (i : ι) :
    (assocG : (B ◇ X) ◇ Y ⇝ _).mat i *
      (((M i ⊗ₖ 1) ⊗ₖ 1) * (assocG : (A ◇ X) ◇ Y ⇝ _).back i)
        = M i ⊗ₖ (1 : Matrix (X i × Y i) _ ℂ) := by
  rw [← one_kronecker_one (m := X i) (n := Y i), ← Matrix.kronecker_assoc,
    Equiv.reindex_pmat, Matrix.mul_assoc]

end

variable [Sound] [HasCellAction] {W : Env ι}
    {P : ℕ} [NeZero P] (p : Fin P) {m : ι → ℕ} [∀ i, NeZero (m i)]
    {X Y : ThermalReg W.thermalScale}
    (x : Cell W (beltP P m ◇ X))

lemma scanTail_pack (y : Cell W Y) :
    scanTail p (run assocG (x ⊠ y)) = run assocG (scanTail p x ⊠ y) := by
  apply (scanTail_pulls p _).unique
  let g : (aisleP p m ◇ X) ◇ Y ⇝ _ := assocG
  exact ((((Cell.pulls_run g (scanTail p x ⊠ y)).inverse g.forward).trans
    ((scanTail_pulls p x).pack_left y)).trans (Cell.pulls_run assocG _)).congr
    (frame_mat (aisleP p m) (beltP P m) X Y (fun i => cut p (m i)))

lemma scan_pack [HasInterchange] (y : Cell W Y) :
    scan p (run assocG (x ⊠ y)) = run assocG (scan p x ⊠ y) := by
  apply (scan_pushes p _).unique
  rw [scanTail_pack]
  let g : (aisleP p m ◇ X) ◇ Y ⇝ _ := assocG
  exact ((((Cell.pushes_run g (scanTail p x ⊠ y)).inverse g.backward).trans
    ((scan_pushes p x).pack_left y)).trans (Cell.pushes_run assocG _)).congr
    (frame_mat (aisleP p m) (rackP m) X Y (fun i => see p (m i)))

lemma scanTail_repeat (y : Cell W Y) :
    scanTail p (cellO W (beltP P m) ⊠ y) = cellO W (aisleP p m) ⊠ y :=
  (scanTail_pulls p _).unique ((boundedInj_cut (w := W.thermalScale) p m).pulls_origin.pack_left y)

lemma scan_repeat [HasInterchange] (y : Cell W Y) :
    scan p (cellO W (beltP P m) ⊠ y) = cellO W (rackP m) ⊠ y := by
  apply (scan_pushes p _).unique
  rw [scanTail_repeat]
  exact (boundedSurj_see (w := W.thermalScale) p m).pushes_origin.pack_left y

lemma scan_run (g : X ⇝ Y) :
    scan p (run (idG ⨷ g) x) = run (idG ⨷ g) (scan p x) := by
  let g₁ : beltP P m ◇ X ⇝ beltP P m ◇ Y := idG ⨷ g
  let g₂ : rackP m ◇ X ⇝ rackP m ◇ Y := idG ⨷ g
  have h := Cell.pushes_run g₁ x
  exact (Cell.pushes_run g₂ (scan p x)).unique
    (Pushes.of_inverse g₂.forward
      (scan_passive p x (run g₁ x) g.mat h.sends)
      (scan_passive p (run g₁ x) x g.back (h.inverse_sends g₁.backward)))
    |>.symm

lemma run_dft_repeat (n : ι → ℕ) [∀ i, NeZero (n i)] (y : Cell W Y) :
    run (dftGate n ⨷ idG) (cellO W (rackP n) ⊠ y) = cellO W (rackP n) ⊠ y := by
  rw [run_par, run_id, ← Cell.base_eq, dftGate, MatrixIso.run_unitary_base]

/-- DFT turns sample-wise phase invariance into one-step rotation invariance. -/
lemma dft_spin
    (h : Sends x x (fun i => diagonal (fun j => ((sample j : ℂ) ^ m i)⁻¹) ⊗ₖ 1)) :
    let y := run (dftGate (fun i => P * m i) ⨷ idG) x
    Sends y y (fun i => spin P (m i) ⊗ₖ 1) := by
  let g : beltP P m ◇ X ⇝ beltP P m ◇ X := dftGate (fun i => P * m i) ⨷ idG
  have e := Cell.pushes_run g x
  apply e.out
  exact (h.trans e.sends).congr fun i => by
    dsimp only [g]
    rw [dftGate_mat, ← mul_kronecker_mul,
      ← mul_kronecker_mul, spin_dft]

end OAI.NumberTheory.Transcendence.Schanuel.Window
