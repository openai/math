module

public import OAI.NumberTheory.Langlands.LatticeModifications.Royal
import OAI.NumberTheory.Langlands.LatticeModifications.BP.Valid.FaceValue
import OAI.NumberTheory.Langlands.LatticeModifications.Shiny
import OAI.NumberTheory.Langlands.LatticeModifications.TenderLinear

/-!
# Paying the off-center prescription

Common-width continuation of normal readings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open Regalia MvPolynomial Lab XP
open _root_.CategoryTheory DG _root_.Filter Topology

variable {ι σ : Type} [Finite σ] {L : Lab σ} {M : Lab (Option σ)} {A : Scene L}
variable (m : Seal.Mode) (X : Gadget A M)
  (p : Regalia ι) (u : ι → σ → ℝ)

/-- Paid reading with the normal argument (minus one yaw derivative). -/
def off (Y : X.V.C.Obj) : ℂ :=
  Regalia.writer
    (p.normal (fun i => op (duo (u i) 0)) (op (duo 0 (-1)))) (X.V.P.χ Y)

/-- Its limit extension to a shared width world (charge, through the base
price). -/
abbrev shared := X.V.late L (railPath σ) (off X p u)

/-- Bare wage equals `v` times width-normal minus off. This expresses the
difference using two ways:
1. Any transaction (width-world realization of a bare section).
2. Actually in the paid/bare worlds, via width comparison.
The ordinary-normal uses the same directional inputs `u` and a 0 argument.
-/
structure Origin (v : ℝ) (wage : (A.sec m).C.Obj → ℂ) : Prop where
  valid : Valid m (railPath σ) X
  paid : X.V.Through (railPath σ L.base) (off X p u)
  extension : (X.V.defer L (railPath σ)).Through L.base (shared X p u)
  along_paid (Y) : shared X p u ((X.V.delay L (railPath σ)).obj Y) = off X p u Y
  along_bare (Z) {F} : A.Ticket m X.V (railPath σ) X.g 1 F →
    wage Z = v * (p.width u ((A.sec m).P.χ Z) - shared X p u (F.obj Z))

  priced : X.V.Leg (X.V.defer L (railPath σ)) L (railPath σ)
    (.id _) (X.V.delay L (railPath σ)) 1
  represented (Y) : ∃ y : (X.V.deferCat L (railPath σ)).bup.pre.Obj,
    Nonempty ((X.V.deferCat L (railPath σ)).bup.ob y ≅ Y)
  limits (y : (X.V.deferCat L (railPath σ)).bup.pre.Obj) :
    Tendsto (fun i => off X p u (y.val i)) UFrame.omega.f
      (𝓝 (shared X p u ((X.V.deferCat L (railPath σ)).bup.ob y)))

variable {m X p u}

theorem Origin.unique {v : ℝ} {w w' : (A.sec m).C.Obj → ℂ}
    (h : Origin m X p u v w) (h' : Origin m X p u v w') : w = w' := by
  obtain ⟨_,t⟩ := h.valid.sold
  exact funext fun Z => (h.along_bare Z t).trans (h'.along_bare Z t).symm

variable [BookLaw] [SealLaw]

theorem Credit.origin {k : ℝ} {w : (A.sec m).C.Obj → ℂ}
    (h : Credit m (railPath σ) X
      (some (p.correction (fun i => duo (u i) 0) (duo 0 (-1)))) k w)
    (ok : Valid m (railPath σ) X)
    (v : ℝ) :
    Origin m X p u v (v • w) := by
  obtain ⟨a,t⟩ := h.tender
  obtain ⟨_,h₀⟩ := ok.credit_width p u
  obtain ⟨a₀,t₀⟩ := h₀.tender
  have minus := t.smul ok.license a (-1)
  have settle := t₀.add minus ok.ready ok.license a₀ (a.smul _)
  have b := a₀.add (a.smul (-1))
  have e : X.V.draw (p.width (fun i => duo (u i) 0)) +
      (-1 : ℂ) • X.V.draw (p.correction (fun i => duo (u i) 0) (duo 0 (-1))) =
      off X p u := by
    funext Y
    rw [Pi.add_apply, Pi.smul_apply, neg_one_smul]
    simp only [Venue.draw, width, correction, patch, off, writer_apply, map_sub,
      LinearMap.sub_apply]
    abel
  rw [e] at settle b
  have bill := ok.license.stock.inPrint
  refine ⟨ok,b,ok.license.late b,fun Y => ?_,fun Z F ticket => ?_,ok.license.leg,
    bill.valid.exists_rep,(b.defer.summable bill).tendsto bill.valid⟩
  · have id := ok.license.collect b
    rw [DG.DMap.collect_one] at id
    exact congrFun id Y
  · have id := settle.via ok.ready ok.license b ticket
    rw [DG.DMap.collect_one] at id
    have ev : shared X p u (F.obj Z) = p.width u ((A.sec m).P.χ Z) + (-1 : ℂ) • w Z :=
      congrFun id Z
    rw [ev, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.BP
