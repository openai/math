module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CellArrayOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificateOps

/-!
# Branch-reordering invariance of arrays

Similar to bringing a constant tensor through a lace in `DigitRing.pack`.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Window Matrix
open scoped Kronecker

section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

private lemma eye_perm (π : I ≃ I) (j : I) :
    eye X j * (π.pmat ℂ ⊗ₖ (1 : Matrix X X ℂ)) = eye X (π.symm j) := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr, Equiv.mul_pmat]
  ext i ⟨j,x⟩
  simp [eye_apply, Equiv.symm_apply_eq]

private lemma pin_perm (π : I ≃ I) (j : I) :
    (π.pmat ℂ ⊗ₖ (1 : Matrix X X ℂ)) * pin X (π.symm j) = pin X j := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr, Equiv.pmat_mul]
  ext ⟨j,x⟩ i
  simp [pin_apply]

end

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction]
variable {X : ThermalReg W.thermalScale} {J : Reg ι}
variable {x : Index J → Cell W X} {y : Cell W (J.post W ◇ X)}

lemma DigitRing.perm (h : DigitRing J x y) (π : ∀ i, J i ≃ J i) :
    DigitRing J (fun j => x (fun i => (π i).symm (j i))) (run (MatrixIso.perm π ⨷ idG) y) := by
  let g : J.post W ◇ X ⇝ _ := MatrixIso.perm π ⨷ idG
  obtain ⟨p,q,h,hp,hq,e⟩ := h
  unfold DigitRing
  rw [Cell.run_val, MatrixIso.act, ← e, ← Rep.rescale_lat, ← Rep.push_lat]
  refine ⟨fun j => p (fun i => (π i).symm (j i)), _, ?_, fun j => hp _, (hq.rescale _).push .., rfl⟩
  constructor
  · obtain ⟨f,hf⟩ := h.curtain
    exact ⟨fun i j => f i ((π i).symm j), fun _ _ => hf _ _⟩
  · intro j
    have : (fun i => eye (X i) (j i) * g.mat i) =
        (fun i => eye (X i) ((π i).symm (j i))) := funext fun i => eye_perm ..
    rw [Rep.push_lit, this]
    exact h.fromEye _
  · intro j
    have : (fun i => g.mat i * pin (X i) ((π i).symm (j i))) =
        (fun i => pin (X i) (j i)) := funext fun i => pin_perm ..
    rw [← this]
    exact (Rep.lit_push _ _ _ g.surj).comp (h.viaPin _)

lemma DigitRing.run_right (h : DigitRing J x y) (g : X ⇝ X) :
    DigitRing J (fun j => run g (x j)) (run (idG ⨷ g) y) := by
  refine h.pushes (fun i _ => g.mat i) (fun j => (x j).pushes_run _) ?_
  refine (y.pushes_run _).congr fun i => ?_
  change 1 ⊗ₖ g.mat i = _
  exact (OAI.Analysis.MatrixNorm.rowBlockDiagonal_const ..).symm

variable {n : ι → ℕ} [∀ i, NeZero (n i)] {d : ℕ} [NeZero d]

lemma turn_right (y : Cell W (rackP n ◇ X)) (g : X ⇝ X) :
    turn (run (idG ⨷ g) y) = run (idG ⨷ g) (turn y) := by
  simp only [turn, ← run_seq]
  rw [par_seq_par, id_seq, seq_id, par_seq_par, seq_id, id_seq]

lemma unturn_right (y : Cell W (rackP n ◇ X)) (g : X ⇝ X) :
    unturn (run (idG ⨷ g) y) = run (idG ⨷ g) (unturn y) := by
  rw [← unturn_turn (run _ (unturn _)), turn_right, turn_unturn]

variable {ok : Cell W (ringP d ◇ X) → Prop}
  {f : Index (rack n) → Index (ringReg ι d) → Cell W X}
  {z : Cell W (rackP n ◇ ringP d ◇ X)}

lemma Fan.perm (h : Fan ok f z) (π : ι → Fin d ≃ Fin d) :
    Fan (fun _ => True)
      (fun l j => f l (fun i => (π i).symm (j i)))
      (run (idG ⨷ (MatrixIso.perm π ⨷ idG)) z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, fun l => ⟨(hg l).1.perm π, trivial⟩, ?_⟩
  rw [unturn_right]
  exact h.run_right _

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- Reordering branches permutes the array, not changing test distances. -/
lemma invariant
    (p : Fin P) (a : Cell W X)
    (z : Cell W (beltP P m ◇ ringP d ◇ X)) (π : ι → Fin d ≃ Fin d) :
    let ref := copies (rack m) (copies (ringReg ι d) a)
    dist (scan p (run (idG ⨷ (MatrixIso.perm π ⨷ idG)) z)) ref = dist (scan p z) ref := by
  intro ref
  have h : run (idG ⨷ (MatrixIso.perm π ⨷ idG)) ref = ref := by
    unfold ref copies
    rw [run_par, run_par, run_id, run_id, ← Cell.base_eq (A := ringP d), MatrixIso.run_perm_base]
  rw [scan_run, ← dist_run (idG ⨷ ((MatrixIso.perm π : ringP d ⇝ ringP d) ⨷ idG)) (scan p z), h]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
