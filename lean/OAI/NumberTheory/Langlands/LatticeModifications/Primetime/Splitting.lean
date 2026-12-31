module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Serial
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Readings
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.Weight

/-!
# Era and ground kernel agreements

Given good Era and Ground recipes earning a coherent fee, and SampleCross
on all swells, slots are shared.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

variable {t : Stereo.Twin} {Z : Type}


variable [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z]
  {C : Calendar}

/-- Stationary-width agreement inputs. -/
structure Split (T : C.Track) (wide : Qty → Prop)
    (r : Recipe C.U C.viewer.lamp Z) (u : Reruns C Z)
    (fee : Qty → Z → ℝ) (fees : C.Row → Qty → Z → ℝ) : Prop where
  good : Recipe.Good T.era r wide fee
  rows : ∀ᶠ j : C.Row in C.frame.f,
    (C.W j.1).CI ∧ Recipe.Good (T.row j.1) (u.atRow j) wide (fees j)
  limit {x} : wide x → ∀ z, Tendsto (fun j => fees j x z) C.frame.f (𝓝 (fee x z))
  cross {x a m c} : wide x → Swell C.machine T.era x a (fun _ => x) m c → ∀ z,
    Tide.Settles (fun i => (C.viewer.lamp i).H) C.replay (glow C.viewer.lamp a)
      (r.k x a z) (fun j => (u.atRow j).k x (snippet C.replay a j) z)

theorem Split.shared
    {T : C.Track} {wide r} {u : Reruns C Z} {fee fees}
    (h : Split T wide r u fee fees)
    {vol : Qty → ℝ} (cal : Calories T.era C.viewer.lamp vol) :
    Shared T wide r u := by
  have pad : 0 ≤ T.era.pad := le_of_eq cal.pad.symm
  constructor
  · intro A m x E c w slot
    refine ⟨cal.hasRoom slot.swarm, h.cross w slot.swell, ?_⟩
    obtain ⟨d, lim, slots⟩ := slot_rows (s := T.era) C.row_holds pad slot
    refine ⟨_, fun j z => d j * fees j x z, h.good.earns w slot.swell, ?_, fun z => lim.mul (h.limit w z)⟩
    filter_upwards [slots, h.rows] with j s g
    exact ⟨g.1, g.2.earns w s.swell⟩
  · intro A m x E c B n y D d w s w' s' le f
    obtain ⟨_, _, slots⟩ := slot_rows (s := T.era) C.row_holds pad s
    obtain ⟨_, _, slots'⟩ := slot_rows (s := T.era) C.row_holds pad s'
    filter_upwards [slots, slots', h.rows] with j t t' g
    exact g.2.sends w t.swell w' t'.swell le (.of_forall (fun _ => le)) _

namespace Serial
open Emission

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
    {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
    {K : Ac.{0}} [Tensor K] {S : Script} {q : Rush.Film l K S}

structure Server (s : Serial q y) (F : Face) (wide : Qty → Prop)
    (r : Recipe s.stage s.v.lamp Z) (u : Reruns s.calendar Z)
    (fee : Qty → Z → ℝ) : Prop where
  good : Recipe.Good (s.station F) r wide fee
  rows : ∀ᶠ j in s.frame.f, Recipe.Good (s.stationAt j.1 F) (u.atRow j) wide fee
  cross : ∃ w, (∀ x, wide x → w x (fun _ => x)) ∧
    Tide.SampleCross s.calendar.replay s.years F s.m w r u.atRow
omit [Serre.Available] in
theorem indexCI : Rush.frame.CI := by
  unfold Rush.frame UFrame.bindConst
  infer_instance

omit [Serre.Available] in
theorem stageCI (s : Serial q y) : s.stage.CI := by
  let := indexCI
  unfold stage Rush.stage UFrame.bindConst
  infer_instance

variable {s' : Serial q y} {F : Face} {wide : Qty → Prop}
    {r : Recipe s'.stage s'.v.lamp Z} {u : Reruns s'.calendar Z}
    {fee : Qty → Z → ℝ}

theorem Server.split (h : s'.Server F wide r u fee) :
    Split (s'.track F) wide r u fee (fun _ => fee) where
  good := h.good
  rows := h.rows.mono (fun _ r => ⟨indexCI, r⟩)
  limit _ _ := tendsto_const_nhds
  cross {x _ _ _} wide sw := by
    obtain ⟨w, c, g⟩ := h.cross
    apply g (c x wide) sw
    have p := sw.white.supports
    exact .of_forall (fun _ => ⟨p, .of_forall (fun _ => p), .of_forall (fun _ => le_rfl),
      tendsto_const_nhds⟩)

end Serial

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
