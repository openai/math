module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.LandsIn
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# Integral comparison with geometric étale

For a field inside qbar, pull Betti back to qbar before comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open MumfordTate

variable {k : Type} [Field k] (X : Cell (SchFT k)) {s : k →+* ℂ}
  (hs : LandsIn s qbar) (p : ℕ) [Fact p.Prime] (i : ℤ)

lemma geom_pt :
    (Sp.map hs.lift).pt (Sp.pt (algebraMap qbar ℂ)) = Sp.pt s := by
  simp [Sp.map_pt, hs.comp_lift]

/-- Integral comparison map landing in geometric cohomology. -/
def geomBETZ : X.HB (Sp.pt s) ℤ i →ₗ[ℤ] X.geomETZ hs.lift p i :=
  (X.bch (Sp.map hs.lift)).BETZ _ p i ∘ₗ
    (X.bc (Sp.map hs.lift)).pullB ℤ i (geom_pt hs)

lemma geomBETZ_apply (x) :
    X.geomBETZ hs p i x =
      (X.bch (Sp.map hs.lift)).BETZ _ p i ((X.bc _).pullB ℤ i (geom_pt hs) x) := rfl

variable [ArtinKit]

lemma isBaseChange_geomBETZ : IsBaseChange ℤ_[p] (X.geomBETZ hs p i) := by
  let f := (X.isCart_bc (Sp.map hs.lift)).pullBEquiv ℤ i (geom_pt hs)
  let b := (X.bch (Sp.map hs.lift)).isBaseChange_BETZ (Sp.pt (algebraMap qbar ℂ)) p i
  refine IsBaseChange.of_equiv ((f.baseChange ℤ ℤ_[p] _ _).trans b.equiv) ?_
  intro x
  calc
    _ = b.equiv (1 ⊗ₜ[ℤ] f x) :=
      congrArg b.equiv (LinearEquiv.baseChange_tmul ℤ ℤ_[p] _ _ (e := f) 1 x)
    _ = 1 • (X.bch (Sp.map hs.lift)).BETZ _ p i (f x) := b.equiv_tmul _ _
    _ = _ := (one_smul ℤ_[p] _).trans
      (congrArg ((X.bch (Sp.map hs.lift)).BETZ _ p i)
        (Along.IsCart.pullBEquiv_apply _ _ _ _ _) |>.trans (geomBETZ_apply ..).symm)

lemma geomBETZ_pullB {X Y : Cell (SchFT k)} (a : X ⟶ Y) (x) :
    X.geomBETZ hs p i (pullB (Sp.pt s) ℤ i a x) =
      geomETZpull hs.lift p i a (Y.geomBETZ hs p i x) := by
  rw [geomBETZ_apply, geomBETZ_apply, ← (Along.comm_bc _ a).pullB ℤ i (geom_pt hs),
    BETZ_pullB]
  rfl

variable {i} in
lemma geomBETZ_shiftB {d j : ℤ} (e : d + j = i) (x) :
    X.geomBETZ hs p j (X.shiftB (Sp.pt s) ℤ e x) =
      X.geomETZshift hs.lift p e ((X.shift d).geomBETZ hs p i x) := by
  rw [geomBETZ_apply, geomBETZ_apply, geomETZshift_apply, ← Along.shiftB_pullB,
    BETZ_shiftB, Along.shift_bc, Along.pullB_lcomp, BETZ_pullB]

end OAI.NumberTheory.Transcendence.Cell
