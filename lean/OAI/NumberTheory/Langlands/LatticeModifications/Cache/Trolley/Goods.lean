module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-! # Goods: deterministic choices from trolley data

No validity implicit. In use, voucher existence and realizability
(if safe) require the station activation theorems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory Supply PIT Emission Cuisine DG

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m}

namespace Trolley

open Limits
open scoped ZeroObject

variable (M : Type)

def blank (X Y : DGCat.{0}) [Stable Y] : Nick M X Y := ⟨0, 0, fun _ => 𝟙 _⟩

-- For use in exposed defs below
def blankHull : h.Hull M := ⟨blank _ _ _, fun _ => blank _ _ _⟩
def blankRack : Rack M h.X h.Y h.tX h.tY := ⟨blank _ _ _, fun _ => blank _ _ _⟩

variable {M} [GeneralizedBooleanAlgebra M] (t : Trolley h M)

def hull : h.Hull M :=
  letI : Nonempty (h.Hull M) := ⟨blankHull _⟩
  Classical.epsilon fun a => Nonempty (t.Voucher a)

def Safe : Prop := t.hull.Safe


structure Realizes (b : Rack M h.X h.Y h.tX h.tY) : Prop extends h.Fit t t.hull b where
  boundedS {z w} : z ∈ F.cone.tube → w ∈ G.cone.tube → ∀ i,
    (b.S.post (vert _ i).enh).Both (fun f =>
      (h.vX.P.price z).MapBounded (h.vY.P.price w) f.h)
  boundedT {z w} : z ∈ F.cone.tube → w ∈ F.cone.tube → ∀ q, t.HotY q →
    (b.T q).Both (fun f =>
      (h.vX.P.price z).MapBounded (h.vX.P.price w) f.h)

def rack : Rack M h.X h.Y h.tX h.tY :=
  letI : Nonempty (Rack M h.X h.Y h.tX h.tY) := ⟨blankRack _⟩
  Classical.epsilon t.Realizes

end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
