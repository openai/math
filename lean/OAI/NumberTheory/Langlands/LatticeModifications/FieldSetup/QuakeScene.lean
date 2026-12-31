module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

/-! # A one-slot scene -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

abbrev QuakeShape.one (a : S.QuakeShape) (s : Bool) (h : Neutral l.perm (a.profile s).word) :
    Shape (l.roster Unit) where
  profile _ := a.profile s
  neutral _ := h

namespace Scope.Quake

variable (q : l.Quake) (s : Bool) (h : Neutral l.perm (q.profile s).word)

abbrev scene : Scene (q.shape.one s h) l.field where
  tag i := q.tag ((q.arr s).panelEquiv i.2)

lemma scene_tags (u : Unit) : (q.scene s h).tags u = q.tags s := rfl
