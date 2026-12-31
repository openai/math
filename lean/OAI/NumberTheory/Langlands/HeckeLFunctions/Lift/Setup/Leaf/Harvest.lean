module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Sound
public import OAI.NumberTheory.Langlands.Hyper.Fruit
public import OAI.NumberTheory.Langlands.Hyper.TrialMap

/-!
# Higher products and maps of trials on leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

open Hyper

/-- Conclusions of col:freeness and col:polynomial. -/
structure Harvest (l : U.Leaf V) : Prop where
  real : l.trial.Fruit D.J l.domain
  complex : l.trial.complex.Fruit D.J (Trial.complexSub l.domain)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {wT : PSquare ℝ V →L[ℝ] W} {wP : P →ₗ[ℝ] W}

lemma Sound.harvest [SplitResult] {r : l.Ready X} (h : Sound r wT wP) :
    l.Harvest :=
  ⟨h.good.fruit h.abundant h.fibers r.solve h.columns,
   h.good.complex.fruit h.abundant.complex h.fibers.complex r.solve.complex h.columns.complex⟩

namespace Transports

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {l' : U'.Leaf V'} {X' : D'.Test}
  {c : U.Compare U' F φ} {g : V →L[ℝ] V'}
  [IsSite D] [IsSite D'] [U.Good] [U'.Good] [HaveOmega k]

variable (h : l.Transports l' c g) (r : l.Ready X) (r' : l'.Ready X')

include h

/-- Map of reduced extensions. -/
def lo : VMor F (U.red.L l.label) (U'.red.L l'.label) :=
  c.redcmp.onL (E := U.red) l.label l'.label ((PSquare.map g).toLinearMap.prodMap φ)
    (fun _ => Prod.ext (h.tensor r r' _).symm rfl)

/-- Map of reduced trials, with labels. -/
def trialMap :
    Trial.Map (.id ℝ) (l.trial.pull F.functor) l'.trial where
  kern := (asHom c.redcmp.onA.hom).semi
  mid := (asHom (h.lo r r').hom).semi
  lab := (PSquare.map g).toLinearMap.prodMap φ
  incl _ _ := Subtype.ext (Prod.ext (map_zero ((PSquare.map g).toLinearMap.prodMap φ)) rfl)
  proj _ _ := rfl

lemma lo_val (Y x) :
    ((h.lo r r').app Y x).val =
      ((PSquare.map g x.val.1.1,φ x.val.1.2),c.d.app Y x.val.2) := rfl

lemma trialMap_lab (b) :
    (h.trialMap r r').lab b = (PSquare.map g b.1,φ b.2) := rfl

lemma trialMap_mid (Y x) :
    (h.trialMap r r').mid.app Y x = (h.lo r r').app Y x := rfl

lemma solve (Y b) :
    (h.trialMap r r').mid.app Y (r.solve.y _ b) =
      r'.solve.y Y ⟨_,h.domain b.prop⟩ :=
  Subtype.ext (Prod.ext rfl (congrArg (fun z => z.app Y) (h.emit b.prop)))

end Transports
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
