module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.InspectCoin

/-! # Coin landing criterion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Through-composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

namespace Exhibit

variable [RoofLaw] {σ : Type} [Fintype σ] {d : σ → ℕ} {dsp : Exhibit w c Y d}


section
variable (dsp)

abbrev film := (bare x U F m).studio.film dsp.pin

abbrev frame : Light.Frame dsp.lamp (dsp.film.post Y.up) ((x.scene U F m).gen c) :=
  Studio.Sightline.frame dsp.sight dsp.pin

end

variable {u : σ → ℚ} (z : dsp.slot u)

abbrev toVault : IsoA (dsp.film.obj w (bundle d u)) (vault U m z.ok) :=
  (step x U).totalIso _ _

def Lands (P : Paint x m) {B : (step x U).cat}
    (b : Mor B (dsp.film.obj w (bundle d u))) :=
  (b ≫ₐ (toVault z).hom).range = z.coin P

abbrev traceFrame (f : X ⟶ ((x.scene U F m).gen c).obj w) :=
  (dsp.ev u).map f ≫ (dsp.frame.iso w _ z.live).hom

lemma lands_frame (check : dsp.Check P f z)
    {B : (step x U).cat} {b : Mor B (dsp.film.obj w (bundle d u))}
    (land : Lands z P b) (mono : b.Monic) :
    Same (traceFrame z f) (Y.up.map b) ∧ Green Y.metal (traceFrame z f) := by
  let i := Y.up.mapIso (faceIso (toVault z))
  have h : traceFrame z f ≫ i.hom = (dsp.ev u).map f ≫ (dsp.verifies z).hom :=
    (Category.assoc ..).trans <| congrArg (_ ≫ ·) (Category.assoc ..)
  have g := green_up dsp.good (Sb.incl_monic (z.coin P))
  constructor
  · apply (Same.postIso_iff i).mp
    erw [h]
    refine Same.trans check (Same.symm ?_)
    change Same (Y.up.map b ≫ Y.up.map (toVault z).hom) _
    erw [← Functor.map_comp]
    exact same_up _ (mono.seq (IsoA.hom_monic _)) (Sb.incl_monic _)
      (land.trans (Sb.range_incl _).symm)
  · refine Green.transfer i ?_ g
    erw [h]
    exact check

end Exhibit
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
