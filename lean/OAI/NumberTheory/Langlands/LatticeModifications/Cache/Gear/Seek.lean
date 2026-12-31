module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.DaylightLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # Moons and rays -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records} {G : Face} {h : Perch x U F G m}
variable {p : x.Buttons} {s : ℕ → ℕ}

theorem seek {ν} (v : h.ValidAt p s) (k : G.supports ν) :
    ∃ l, h.Moon l ∧ l.width = ν := by
  obtain ⟨_,a⟩ := v.gy
  obtain ⟨w,u,z⟩ := a.decks.leading.refill a.scenery.rolesSeed.has
    Spare.empty.batchSpare (Allowed.empty (F := G)).valid (Wallet.const a.decks.growing k)
  exact ⟨⟨w,ν⟩, ⟨u,(Approaches.const k).congr (z.mono fun _ h => h.2.2.symm)⟩,rfl⟩

end

open Cuisine
open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}

variable (H : h.Listed p s σ r) (Ω : M)
variable [DaylightLaw]

theorem bright (l) {d : Unit → ℕ} {a} (v : h.tX.Pencil d a) (w : White t.fx a) :
    (car H Ω l).Bright v :=
  ⟨w.zero,w.pos,(DaylightLaw.lighted H Ω).highX l w v⟩

include H Ω in
theorem seekPens [MicLaw] : ∃ L, Ray t.fx s L ∧ Nonempty (Pens h L) := by
  obtain ⟨L,t⟩ := (DaylightLaw.lighted H Ω).rayX
  exact ⟨L,t, ⟨((MicLaw.current H.valid.gx).dial t.ok).some.pencil⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
