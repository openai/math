module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Pillar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Axle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Hops
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Expansion

/-! Stationary pulses on pillar and column. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear Stereo
open _root_.CategoryTheory
namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  (H : h.Listed p s σ r)

open Haven Wharf

variable (Ω : M) (l l' : Aglet I) {d : Unit → ℕ} {a : Lab.Stencil Unit t.fx}
  (P : h.tX.Pencil d a) {T : Type} {f : Filter T} {Z : Heart}

abbrev write : (home H Ω l).Stroke P where
  step e := (any_step (P.f.map e)).choose
  acts _ := (any_step _).choose_spec

abbrev quill (u : Dial h.ex U t.fx m d a) :
    (home H Ω l).Stroke u.pencil := ⟨hop h u, hop_arrow h u⟩

variable [MicLaw]

abbrev restCore : Perch.Core (𝟙 h.X) :=
  shaft _ linked_id (MicLaw.current H.valid.gx).quiet

abbrev ownPillar {u : (L H).Fife f Z} {g : Gate u.tube u.tube}
    (ok : ∀ v, g.allows (Iso.refl (u.tube.rate v))) {v w}
    (k : NudgeS u false v w) :
    Pillar (x := home H Ω l) (y := home H Ω l') g (restCore H) (write H Ω l P) (write H Ω l' P) v w where
  pulse h := (k.slip ((home H Ω l).on h.1)).solo (fun _ => ok _)
  wire e _ h j := by
    rw [pause (home H Ω l') (e := (restCore H).bend.peg e) rfl]
    exact (Pulse.move_id ..).mpr (k.rides _ _ ((home H Ω l).branch_spin e _))
  horiz _ _ _ := k.rides _ _ ((home H Ω l).curve_spin _ _)

abbrev ownColumn {u : (R H).Fife f Z} {g : Gate u.tube u.tube}
    (ok : ∀ v, g.allows (Iso.refl (u.tube.rate v))) {v P w Q}
    (k : NudgeT u true v P w Q) :
    Column (x := home H Ω l) (y := home H Ω l') g (restCore H) v P w Q where
  pulse _ := (k.slip ((home H Ω l).grow _)).solo (fun _ => ok _)
  wire e := by
    rw [wait (home H Ω l') (e := (restCore H).bend.peg e) rfl]
    exact (Pulse.move_id ..).mpr (k.rides _ _ ((home H Ω l).can_run e))
