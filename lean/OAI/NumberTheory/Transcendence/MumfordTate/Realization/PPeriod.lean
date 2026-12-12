module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Matrix
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed

/-!
# p-adic periods for framed cells

Use the chosen complex place of Qpbar (`pEmbedAlg p ι`) that is
compatible with `ι : qbar →+* Qpbar p`. This gives a convenient way
to specify the étale basis on the geometric fiber.

Independence from this auxiliary choice for cells over algebraic
numbers will follow from a formula using the qbar-fiber basis.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence
open Deep Arith.Local

variable {k : Type} [Field k] {s : k →+* ℂ}

lemma MumfordTate.LandsIn.pEmbedAlg_comp (hs : LandsIn s qbar)
    (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (pEmbedAlg p ι).comp (ι.comp hs.lift) = s :=
  RingHom.ext fun x => pEmbedAlg_ι _ _ (hs.lift x)

namespace Cell.Frames

variable {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
  (r : X.Frames s i n)
  (pp : PP) (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p)

open Classical in
/-- The p-adic comparison in the frames (étale to de Rham).
For use when s factors through pEmbedAlg. -/
def pPeriod : GL n (BD p) :=
  if h : ∃ u : k →+* Qpbar p, (pEmbedAlg p ι).comp u = s then
    let f := X.bc (Sp.map h.choose)
    pp.period
      (fun j => f.pullD i (r.d j))
      (fun j => f.etLift p i (Geo.hol_pt_comp h.choose_spec) (r.b j))
  else 1

attribute [irreducible] pPeriod

lemma pPeriod_def {u : k →+* Qpbar p} (hu : (pEmbedAlg p ι).comp u = s) :
    r.pPeriod pp p ι = pp.period
      (fun j => (X.bc (Sp.map u)).pullD i (r.d j))
      (fun j => (X.bc (Sp.map u)).etLift p i (Geo.hol_pt_comp hu) (r.b j)) := by
  have h : ∃ u : k →+* Qpbar p, (pEmbedAlg p ι).comp u = s := ⟨u,hu⟩
  have e : u = h.choose := RingHom.ext fun x => (pEmbedAlg p ι).injective
    (DFunLike.congr_fun (hu.trans h.choose_spec.symm) x)
  subst u
  rw [pPeriod, dite_eq_left h]

/-- The p-adic comparison embedded in ℂ. -/
def pPeriodC : GL n ℂ :=
  GeneralLinearGroup.map (pEmbed p ι) (r.pPeriod pp p ι)

end Cell.Frames
end OAI.NumberTheory.Transcendence
