module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Contact
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.AF.InRoll

/-! # Dynamic pole in a year -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {α : house x U F m ⟶ house y V F n} {H : Heart}

section
variable (x U F m)

/-- Year playbill. -/
abbrev bill := (x.stage U).bill F m

/-- Net to seed map used by `pos`. -/
abbrev row : (net x U F m).Map (bill x U F m).seeds :=
  Graph.row _ _ (0 : Idle)

/-- Annual readings over a common coefficient heart.
Thus an evaluation of a point in `house` can be compared with
the specified raw fees of the pole. -/
structure Pole (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (d : σ → ℕ) (s : Lab.Stencil σ F) (H : Heart) where
  dial : Dial x U F m d s
  via : AF (bill x U F m).reader.heart.C H.C

end

namespace Pole

variable (a : Pole x U F m d s H)

/-- Canonical fee roll on net, in common coefficients. -/
abbrev log : Roll (net x U F m) (Line ℚ d) H.C :=
  ((logbook (bill x U F m) a.dial).pre (row x U F m)).post a.via.inRoll

abbrev coin (i : Mint H) : Mint (bill x U F m).reader.heart :=
  i.pull a.via

abbrev watch (i : Mint H) : (house x U F m).Obj ⥤ Line ℚ d ⥤ i.metal.C.Obj :=
  lineView _ F.cone a.dial (a.coin i)

/-- Calibration frame at a pole. -/
abbrev Viewfinder (i : Mint H) :=
  (a.log.post i.up).Frame ((pos x U F m).post (a.watch i))

abbrev seen (c : (bill x U F m).Cast) (i : Mint H)
    (r : Render _ F.cone (a.coin i)) : a.Viewfinder i :=
  (glance a.dial c r).pre _

end Pole

variable {a : Pole x U F m d s H} {b : Pole y V F n d s H}

/-- Annual guarantee that a contact will be heard.
No dependence of contact fees on calibration choices.
-/
def Audible (α : house x U F m ⟶ house y V F n) (c : Contact a.log b.log) : Prop :=
  ∀ i : Mint H, i.Good 1 →
    ∀ (u : a.Viewfinder i) (v : b.Viewfinder i), (c.post i.up).Heard α.h u v

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
