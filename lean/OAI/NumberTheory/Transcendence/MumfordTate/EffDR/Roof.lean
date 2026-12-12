module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.Eff.Cochain

/-!
# Giving and reading de Rham classes
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

open Cell

/-- Effective test on pullback maps via comparison. -/
class EDRTests : Prop where
  test : Can (EDRFIELD K, ECELL K X Y, INPUT (i : ℤ) (f : X ⟶ Y),
    semi (Function.Injective (pullD i f)) ∧ₑ
    semi (Function.Bijective (pullD i f)) ∧ₑ
    (INPUT g, semi (pullD i f = pullD i g)))

namespace DRRoof

variable {K : Type} [Field K] {X : Cell (SchFT K)} {i : ℤ}

def cls (r : DRRoof X i) : (r.A.obj.coh (NΓ K)).H i :=
  (r.A.obj.coh (NΓ K)).cl r.z

lemma pullD_val (r : DRRoof X i) :
    pullD i r.f r.val = r.A.obj.fromForms i r.cls :=
  (LinearEquiv.ofBijective _ r.bijective).apply_symm_apply _

@[effect] lemma fields :
    Can (ALL (K : Type) [Field K] [ERep K] (X : Cell (SchFT K)) [CellRep X] (i : ℤ),
      INPUT r : DRRoof X i, getE r.A ∧ₑ getE r.f ∧ₑ getE r.terms) := by
  eff_intro' K X i (r,h)
  eff_apply h

@[effect] lemma get_z [EDRForms] :
    Can (ALL (K : Type) [Field K] [ERep K], enumRing K ⟶ₑ
      ALL (X : Cell (SchFT K)) [CellRep X],
      INPUT (i : ℤ) (r : DRRoof X i), getE r.z) := by
  eff_intro' K X i r
  eff_apply CochainEff.of_diagonal
  · eff
  · eff
  · eff
  · eff_change getE r.terms
    eff

@[effect] lemma get_cls [EDRForms] :
    Can (ALL (K : Type) [Field K] [ERep K], enumRing K ⟶ₑ
      ALL (X : Cell (SchFT K)) [CellRep X],
      INPUT (i : ℤ) (r : DRRoof X i), getE r.cls) := by
  eff_intro' K X i r
  have := r.cycle
  unfold cls
  eff

@[effect] lemma ctor :
    Can (ALL (K : Type) [Field K] [ERep K] (X : Cell (SchFT K)) [CellRep X],
      INPUT (i : ℤ) (A : SCell K), INPUT f z, ALL hs ha hb hz,
      getE (⟨A,hs,ha,f,hb,z,hz⟩ : DRRoof X i)) := by
  eff_intro' K X i A f z hs ha hb hz
  eff_change getE A ∧ₑ getE f ∧ₑ getE (fun j => z.val j (i - A.obj.deg j))
  eff

@[effect] lemma get_val :
    Can (ALL (K : Type) [Field K] [ERep K] (X : Cell (SchFT K)) [CellRep X] (i : ℤ),
      INPUT r : DRRoof X i, getE r.val) := by
  eff_intro' K X i r
  eff_use r
  · eff
  · rfl

end DRRoof

/-- To give a class: given a smooth affine resolution, give the
pullback as a class on global forms. -/
lemma writeHD :
    Can (ALL (K : Type) [Field K] [ERep K] (X : Cell (SchFT K)) [CellRep X],
      INPUT (i : ℤ) (A : SCell K) (f : A.obj ⟶ X),
      ALL (_ : ∀ j, Smooth (A.obj.X j).π) (_ : ∀ j, IsAffine (A.obj.X j).X)
        (_ : Function.Bijective (pullD i f)) (x : X.HD i),
      INPUT y, ALL _ : pullD i f x = A.obj.fromForms i y,
      getE x) := by
  eff_intro' K X i A f hs ha hb x (y,h) e
  eff_obtain z hz := h
  let r : DRRoof X i := ⟨A,hs,ha,f,hb,z,hz.1⟩
  have v : r.cls = y := hz.2
  have he : r.val = x := hb.1 ((r.pullD_val.trans (congrArg _ v)).trans e.symm)
  rw [← he]
  unfold r
  eff

end OAI.NumberTheory.Transcendence.Effective
