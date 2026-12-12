module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Reindexing the Schwarz bound

Credit as in `Gauge`. `horizontal` adapts previous-project
`MumfordTate.Spec.VDisc` (`horizontal_push`) for reindexing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Topology
open scoped Matrix.Norms.Frobenius

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] (e : n ≃ m)

namespace Rank

abbrev matrix : Mat n ≃ₐ[ℝ] Mat m := reindexAlgEquiv ℝ ℂ e

def cont : Mat n →L[ℝ] Mat m :=
  (matrix e).toLinearEquiv.toLinearMap.toContinuousLinearMap

def pairing (B : Pairing n) : Pairing m where
  Q := matrix e B.Q
  herm := B.herm.submatrix _
  isUnit := B.isUnit.map _
  L := B.L

abbrev vec := LinearEquiv.funCongrLeft ℂ ℂ e.symm

def flag (F : Filtration n) : Filtration m :=
  fun i => (F i).map (vec e).toLinearMap

lemma mulVec (A : Mat n) (v : n → ℂ) :
    matrix e A *ᵥ vec e v = vec e (A *ᵥ v) := by
  change (A.submatrix _ _) *ᵥ (v ∘ e.symm) = _
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rfl

lemma frame {B : Pairing n} {F : Filtration n} {p : n → ℤ} {A : Mat n}
    (h : IteratedPeriods.PolarizedFlagFrame B F p A) :
    IteratedPeriods.PolarizedFlagFrame (pairing e B) (flag e F) (p ∘ e.symm) (matrix e A) where
  isUnit := h.isUnit.map _
  step j := h.step _
  push := by
    ext i w
    have hu := h.isUnit.map (matrix e)
    obtain ⟨w, rfl⟩ := mat_surj hu w
    obtain ⟨v, rfl⟩ := (vec e).surjective w
    rw [mulVec_mem_push_iff hu, mulVec]
    rw [flag, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, h.mem]
    exact (e.forall_congr_left (p := fun j => p j < i → v j = 0)).symm
  diag := by
    change matrix e Aᴴ * matrix e B.Q * _ = _
    rw [← map_mul, ← map_mul, h.diag]
    exact submatrix_diagonal_equiv (fun i => (-1 : ℂ)^p i) e.symm

variable {B : Pairing n} {F : ℂ → Filtration n} {p : n → ℤ} {g : Gauge n} {z : ℂ}

omit [DecidableEq n] [DecidableEq m] in
lemma horizontal (hf : Horizontal F z) : Horizontal (flag e ∘ F) z where
  rank i := by
    have h (x) : Module.finrank ℂ ((flag e ∘ F) x i) = Module.finrank ℂ (F x i) :=
      LinearEquiv.finrank_map_eq _ _
    simp_rw [h]
    exact hf.rank i
  lift i := by
    let L := (vec e).toLinearMap.toContinuousLinearMap
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,rfl,hd⟩ := hf.lift i x hx
    exact ⟨L ∘ s, ⟨(L.analyticAt _).comp hs.hol,
      hs.mem.mono fun _ h => ⟨_, h, rfl⟩⟩, rfl, fun a => by
        rw [fderiv_comp _ L.differentiableAt hs.hol.differentiableAt, L.fderiv]
        exact ⟨_, hd a, rfl⟩⟩

lemma disk (hf : Disk B F) : Disk (pairing e B) (flag e ∘ F) := by
  intro z hz
  obtain ⟨_, _, h⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive (hf z hz).1
  exact ⟨(frame e h).positive, horizontal e (hf z hz).2⟩

def gauge (g : Gauge n) : Gauge m :=
  fun z => Units.map (matrix e).toMulEquiv.toMonoidHom (g z)

lemma ortho (hg : Ortho B F p g z) :
    Ortho (pairing e B) (flag e ∘ F) (p ∘ e.symm) (gauge e g) z where
  frames := hg.frames.mono fun _ => frame e
  smooth := hg.smooth.continuousLinearMap_comp (cont e)

lemma theta_reindex (hg : Ortho B F p g z) (v : ℂ) :
    theta (p ∘ e.symm) (gauge e g) z v = matrix e (theta p g z v) := by
  have hd : fderiv ℝ (fun x => (gauge e g x).val) z v =
      matrix e (fderiv ℝ (fun x => (g x).val) z v) :=
    congrArg (fun L : ℂ →L[ℝ] Mat m => L v)
      (((cont e).hasFDerivAt.comp z
        (hg.smooth.differentiableAt (by decide)).hasFDerivAt).fderiv)
  have h : flat (gauge e g) z v = matrix e (flat g z v) := by
    unfold flat
    rw [hd, map_mul]
    rfl
  unfold theta
  rw [h]
  rfl

lemma norm_matrix (A : Mat n) : ‖matrix e A‖ = ‖A‖ := by
  rw [frobenius_norm_def, frobenius_norm_def, ← e.sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [show matrix e A (e i) (e j) = A i j by
    change A (e.symm _) (e.symm _) = _
    simp]

end Rank

open Rank in
include e in
lemma Bound.reindex {C : ℝ} (h : Bound m C) : Bound n C := by
  intro B F p g hf hg v
  have hp : psi (p ∘ e.symm) (gauge e g) 0 v = matrix e (psi p g 0 v) := by
    unfold psi
    rw [theta_reindex e hg]
    rfl
  simpa only [hp, theta_reindex e hg, norm_matrix] using h (disk e hf) (ortho e hg) v

lemma Schwarz.rankBound (h : Schwarz) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : Type) [DecidableEq n] [Fintype n],
      Fintype.card n ≤ d → Bound n C := by
  obtain ⟨C, cp, ca⟩ := Schwarz.byRank d
  exact ⟨C, cp, fun n _ _ hn => Bound.reindex (Fintype.equivFin n) (ca _ hn)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
