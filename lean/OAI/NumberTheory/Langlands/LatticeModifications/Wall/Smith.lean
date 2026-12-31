module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Refining roofed comparisons

* extend maps to a new layer from prescribed special-fibre maps;
* pull models through a partial roof (Arch) by realizing the pulled
  model height. The roof to the new model is constructed on the same
  choice space (base-changed), over the given Arch.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}

variable {M : Model O T} {src : U ⟶ M.space}

namespace Arch

/-- A special-fibre lift of an arch from a plain layer. The actor
transformation in the lift is the same. -/
structure Glaze (O' : Layer S') (P : Arch M (.plain S' O'.level) T' src) where
  top : M.port src ⟶ O'.sp
  map : GD.Map (M.foyer src) O'.spAct.gd top
  over : top ≫ O'.spBase = P.top ≫ Layer.spBase _
  actor {A} (a : (M.foyer src).arr A) :
    (map.arr.app a).actor = (P.topMap.arr.app a).actor

/-- Arch `Q` realizes the glaze: lifting through the new layer. -/
structure Realizes (Q : Arch M O' T' src)
    {P : Arch M (.plain S' O'.level) T' src} (g : P.Glaze O') : Prop where
  tgt : Q.tgt ≫ O'.forget = P.tgt
  actor {A} (a : (M.gd.restrict src).arr A) :
    (Q.map.arr.app a).actor = (P.map.arr.app a).actor
  top : Q.top = g.top
  topMap : Q.topMap.arr = g.map.arr

end Arch

/-- Portico `Q` lifts through the new model. -/
structure Portico.Lifts {N : Model O' T'}
    (Q : Portico M N src) (P : Arch M O' T' src) : Prop where
  tgt : Q.tgt ≫ N.map = P.tgt
  arr : Q.map.arr ≫ N.gdMap.arr = P.map.arr
  top : Q.top = P.top
  topMap : Q.topMap.arr = P.topMap.arr

open Portico

class SmithAPI (R : Roster) : Prop where
  pre {S S' : Shape R} {O L : Layer S} {O' : Layer S'} {T T'}
      {M : Model O T} {X : Model L T} {U V : Space R.k}
      {src : U ⟶ M.space} {v : V ⟶ X.space}
      {P : Arch M O' T' src} {J : Precision S} {J' : Precision S'} :
    P.Holds J J' → ∀ (σ : Shift X v M src),
    M.Valid → X.Valid → X.Loose J → (P.preArch σ).Holds J J'
  inflate {S S' : Shape R} {O : Layer S} {O' : Layer S'}
      {T T'} {M : Model O T} {U : Space R.k} {src : U ⟶ M.space}
      {P : Arch M (.plain S' O'.level) T' src}
      (g : P.Glaze O') :
    O'.Valid →
    ∃ Q : Arch M O' T' src, Q.Realizes g ∧
      ∀ {J J'}, P.Holds J J' → Q.Holds J J'

  refineModel {S S' : Shape R} {O : Layer S} {O' : Layer S'} {T T'}
      {M : Model O T} {N : Model O' T'}
      {U : Space R.k} {src : U ⟶ M.space}
      {P : Arch M O' T' src}
      {J : Precision S} {J' : Precision S'} :
    P.Holds J J' →
    M.Nice → N.Nice → N.Loose J' →
    ∃ (X : Model O T) (m : X.Map M),
      X.Nice ∧ X.Loose J ∧
      m.layer = .refl O ∧ X.act.Equivariant M.act m.map ∧
      ∀ {V : Space R.k} {v : V ⟶ X.space} (σ : Shift X v M src),
      σ.map = m →
      ∃ Q : Portico X N v, Q.Lifts (P.preArch σ)

namespace Arch

lemma Holds.pre [SmithAPI R] {L : Layer S} {X : Model L T}
    {V : Space R.k} {v : V ⟶ X.space}
    {J : Precision S} {J' : Precision S'} {P : Arch M O' T' src}
    (h : P.Holds J J') (σ : Shift X v M src) :
    M.Valid → X.Valid → X.Loose J → (P.preArch σ).Holds J J' :=
  SmithAPI.pre h σ

lemma Glaze.inflate [SmithAPI R]
    {P : Arch M (.plain S' O'.level) T' src}
    (g : P.Glaze O') :
    O'.Valid →
    ∃ Q : Arch M O' T' src, Q.Realizes g ∧
      ∀ {J J'}, P.Holds J J' → Q.Holds J J' :=
  SmithAPI.inflate g

lemma Holds.refineModel [SmithAPI R] {P : Arch M O' T' src}
    {J : Precision S} {J' : Precision S'}
    (h : P.Holds J J') {N : Model O' T'} :
    M.Nice → N.Nice → N.Loose J' →
    ∃ (X : Model O T) (m : X.Map M),
      X.Nice ∧ X.Loose J ∧
      m.layer = .refl O ∧ X.act.Equivariant M.act m.map ∧
      ∀ {V : Space R.k} {v : V ⟶ X.space} (σ : Shift X v M src),
      σ.map = m →
      ∃ Q : Portico X N v, Q.Lifts (P.preArch σ) :=
  SmithAPI.refineModel h

end Arch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
