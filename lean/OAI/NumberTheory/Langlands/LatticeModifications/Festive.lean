module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
public import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic
public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.BUPSlide

/-! # Traveling actor calibrated on a venue -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG _root_.CategoryTheory

variable {ι : Type} {L : Lab ι} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

namespace Lab.Venue
variable (V : L.Venue) (e : Performance V.C N)

/-- Regular measuring action; lit along the tube (not talking here
about coherence or price-completeness of V). -/
structure Festive : Prop where
  regular : Calibration.Regular e.action
  lit {z} : z ∈ L.tube → Calibration.Lit e.action (V.P.price z)
  factor (a) {z} : z ∈ L.tube →
    (V.P.price z).Factor (V.P.price z) (fun x => e.action x a) (len N a)

variable {V e}

lemma Festive.access (h : V.Festive e) (a) :
    L.Access V.P.price V.P.price (e.actor a) := by
  rcases ((len N).nonneg a).eq_or_lt with g|g
  · refine Or.inr ?_
    obtain ⟨_,hz⟩ := Scene.tube_nonempty L
    have f := h.factor a hz
    erw [← g,Price.Factor.zero] at f
    exact f
  · exact Or.inl ⟨_,fun _ hz => Price.Factor.mk_shows (h.factor a hz) g⟩

end Lab.Venue

namespace Scene

structure Carnival (A : Scene L) (m : Seal.Mode) (r : A.seed.Carriage N)
    (e : Performance (A.sec m).C N) : Prop extends (A.sec m).Festive e where
  rides : r.Rides (A.gen m).trace e.action
  acoustic : A.Acoustic m

variable [SealLaw]
    {A : Scene L} {m : Seal.Mode} {r : A.seed.Carriage N}
    {e : Performance (A.sec m).C N}

lemma Carnival.slide (h : A.Carnival m r e)
    {D : DGCat.{0}} [Stable D] {q : Lab.Prices ι D}
    (c : L.Clear m q)
    {t : Performance D N} (u : ∀ a, L.Access q q (t.actor a))
    {g : A.seed.Rep D.Obj} (k : r.Rides g.trace t.action)
    {w} {F : (A.sec m).C ⟶ D} (a : A.At m q g w F) :
    e.action.DSlide t.action F := by
  have d := k.rep a.gen.some
  exact h.acoustic.move c e t h.toFestive.access u a.runs
    (h.rides.tune (f := acFunctor F.rep.h) d).some

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
