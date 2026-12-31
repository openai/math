module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Airship.Registry
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Legs

/-! Annual coupon for carriage across a lens pole -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Airship

open Projector

variable {x : Wharf K I Z} {y : Wharf K J Z} {π : x.U.Branch y.U}
variable {P : Projector x.lot y.lot π}
variable {k : Airship P l}
variable {a : x.Grain} {a' : y.Grain} {p : x.Parcel} {p' : y.Parcel} {d : Bool}
variable {w : CoreGrain K I} {f : k.Leaf a p a' p'}



variable (h : Held d f w) (s : BackSale f k.X.c.R k.Y.c.R w)
include h

theorem leg_draw (b : k.high s.core) :
    Draw (k.code b).gross h.book.gross
      (k.X.ovr.legArrow d s.f) (k.Y.ovr.stroke s.k) (k.Y.ovr.legArrow d s.g) := by
  refine Contract.draw _ _ (k.X.ovr.track_leg _ _ h.front.anchor.raise.stop)
    (k.Y.ovr.track_stroke _) (k.Y.ovr.track_leg _ _ h.back.anchor.raise.stop)
    (Eventually.of_forall fun i a b => ?_)
  exact bazaar_sail k.plug a b (s.sail k.stamp (k.tick i) d k.plug)

theorem core_grows : x.Grow (k.left s.core) :=
  have : Copy ((x.yr.resize x.B).harbor x.U x.G x.m)
    s.core (load (k.X.P a p) (k.left w)) :=
      ⟨s.copy.word,s.copy.width,s.copy.rank⟩
  this.grown h.front.shifted

omit h in
theorem core_ag :
    (k.left s.core).ag = (k.left w).ag ∧ (k.right s.core).ag = (k.right w).ag := by
  have e : s.core.w = w.w := s.copy.word
  have e' : s.core.width = w.width := s.copy.width
  change Aglet.mk s.core.w s.core.width = _ ∧ Aglet.mk (s.core.w ∘ π.base) s.core.width = _
  rw [e,e']
  exact ⟨rfl,rfl⟩


variable [GeneralizedBooleanAlgebra Z] (ok : k.Ready)
include ok

theorem Held.bears :
    k.gate.Bears (crown h.front.anchor.raise h.back.anchor.raise h.book.gross) := by
  obtain ⟨s⟩ := (ok.sale f).back ok.rich ok.bank w
  obtain ⟨e,e'⟩ := core_ag s
  have g := core_grows h s
  have b : k.high s.core := h.front.wiseQ g e
  exact bears_coupon _ _ _ (ok.tuned g b) g e (ok.admits _ g) e'
    s.fu s.ku s.gu (s.old.stroke _) (leg_draw h s b)

def Held.flag :
    Flag k.gate (k.X.post d a p (k.left w)) (k.Y.post d a' p' (k.right w))
      h.front.banner h.back.banner h.book.gross :=
  fly _ _ (h.bears ok) (h.front.minted ok.count) (h.back.minted ok.count') (h.earn ok)

abbrev Held.pulse :
    Pulse k.gate (k.X.post d a p (k.left w)) (k.Y.post d a' p' (k.right w)) :=
  (h.flag ok).val

