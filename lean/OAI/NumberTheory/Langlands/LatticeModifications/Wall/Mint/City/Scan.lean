module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.ScanFuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.ScanPrice
public import OAI.NumberTheory.Langlands.AG.Dormant.EngineAPI.Engine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Dot.ScanMatch

/-! # Detection by a minimal-scale test -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  [GD.FloorAPI R.k] [AmpleAPI] [StampAPI] [ChartDimAPI R.k]
  [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [TriangleAPI.{max 1 u} R.k]
  [HearthAPI.{max 1 u} R.k]

lemma detects_scan (s : C.Sheltered) : C.Detects where
  detect {i z n P} h := by
    by_contra e
    obtain ⟨t,l,r⟩ := Speck.below e
    let b := Set.univ ⊆ (i.spot t).cap
    let d : C.Dot b := ⟨i,t,P,r,Iff.rfl⟩
    have : Hearth (C.scan b n) := hearth n s
    obtain ⟨_,_⟩ := HearthAPI.detect (C.scan b n) (extremes n)
      (fun _ => Dot.strict _ _) (fun _ => Dot.fair _ _)
    have : Confluent (C.scan b n) := confluent
    have q := Road.focus_match (.id i) (t:=t) (by simpa) h
    rw [map_zero, Battalion.Move.id_poly] at q
    exact d.impossible n q

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
