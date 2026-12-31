module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skate
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Weld

/-! # Bridge of a sliding eyepiece -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {n : T.Records} {G : Face}
    {e : (x.scene U F m).seed.Map (x.scene U G n).seed}
    {t : Narrow x} {a : ℚ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}


namespace Skate

variable (k : Skate e t a d) {j : ℕ} (pr : (bare x U F m).Production F.cone j)


variable [CastLaw] [CanvasLaw]

def showback : k.ep.bareRoll.Match ((bare x U F m).studio.film k.cal.pencil) where
  live {w i} := (k.rewind pr).live (i := w) (t := i)
  iso := (k.rewind pr).iso
  test w _ _ f l l' := by
    erw [film_map pr.toStocked.cast k.cal w f l l']
    exact (k.rewind pr).test w f l l'
  edge f i l l' := (k.rewind pr).edge f i l l'

variable (c w)

/-- Exhibit at the master mint and a chosen sightline. -/
abbrev exhibit :=
  flowing c w k.cal.pencil pr k.high (bare x U F m).studio.heart.master.toGood
    (pr.valid.sightline c (bare x U F m).studio.heart.master.toGood).some

def bridge : k.ep.Bridge (k.exhibit c w pr) where
  enters := k.enters
  covers := k.covers
  route := k.route
  soft := k.soft
  links := k.showback pr

end Skate
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
