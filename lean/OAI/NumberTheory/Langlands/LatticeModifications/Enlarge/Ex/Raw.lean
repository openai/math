module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Formed
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-! # Applicant criterion at level of raw evaluations -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab
open Probe
open scoped Ac

variable {κ σ : Type} {M : Lab κ} [Fintype σ] {d : σ → ℕ}
  {G : Graph} {H : Heart} {m : Seal.Mode} {s : Stencil σ κ} {R : Roll G (Line ℚ d) H.C}

/-- Criterion via a literal paid studio retaining a probe.
The stencil, index type, degrees and therefore Probe index category are shared.
Need not use the same whole tester! -/
theorem raw_model [CanvasLaw] {U : Studio κ} {b}
    (v : U.Valid M b) (k : G.Map U.seed) (w : U.test.Pencil d s)
    (ink : AF H.C U.heart.C)
    (exact_ : ink.Exact) (mass : ∀ x, len U.heart.C (ink x) = len H.C x)
    (i : ((U.film w).pre k).Match (R.post (inkFunctor ink))) :
    ((U.stage M).sec m).Staffed ∧
    Model m s R ((U.stage M).sec m) (((U.stage M).gen m).pre k) := by
  let Z := U.heart.mint
  have z : Z.Good 1 := U.heart.master.toGood
  let Y : Mint H := ⟨Z.metal,ink.seq Z.lift⟩
  have y : Y.Good 1 :=
    ⟨z.metal,fun _ _ _ _ _ h => z.exact (exact_ h),z.pos,fun x =>
      (z.mass (ink x)).trans (by rw [mass])⟩
  refine ⟨⟨v.rich.finite,_,v.bench _⟩,fun _ hx => v.ready.complete _ hx,Y,_,y,?_⟩
  exact ((v.beam m z w).pre k).restrict (i.post Z.up)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
