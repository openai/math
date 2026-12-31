module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.PriceCuts

/-! # Packet Euler value from a reading -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab

-- The polynomial identity follows exactly as in Illum.charge.
lemma postmark [CanvasLaw] {ι : Type} {U : Studio ι} {L : Lab ι} {b : ℕ}
    (v : U.Valid L b)
    {Y : Mint U.heart} (y : Y.Good 1)
    {c : Seal.Mode} {p} (one : U.test.rank p = 1)
    {X : ((U.stage L).sec c).C.Obj} {A : U.heart.C}
    (e : (U.seen L c Y p).obj X ≅ Y.up.obj A) :
    MvPolynomial.eval (rc (qr (U.test.label p))) (((U.stage L).sec c).P.χ X) =
      (len U.heart.C A : ℂ) := by
  have j := v.priced y
  have : Finite ι := v.rich.finite
  have eq : ((U.stage L).sec c).P.χ X =
      (U.test.venue Y.metal.price j.feasible).P.χ ((U.look Y L c).h.obj X) := by
    apply L.ext_on_tube
    intro z hz
    rw [← (v.bench c).charge hz, ← j.bench.charge (v.inside hz)]
    exact ((DMap.shows_one.mp ((v.look c y).shows hz)).charge X).symm
  rw [eq]
  have h := j.represents ((U.look Y L c).h.obj X) p
  rw [one, Complex.ofReal_one, one_mul] at h
  exact h.symm.trans <| (Y.metal.price.Z_iso e).trans <|
    (y.metal.integral.Z_iHeart (Y.lift A)).trans (by rw [y.mass, one_mul])

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
