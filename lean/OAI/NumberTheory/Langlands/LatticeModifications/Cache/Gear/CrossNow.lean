module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Pays
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Seek
import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag

/-! # Crossings of carts -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Cuisine
open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
variable {H : h.Listed p s σ r} {H' : h'.Listed q s σ r'} {Ω : M}
variable {l : Aglet I} {l' : Aglet J}

variable {u : h.X ⟶ h'.X} {w : h.Y ⟶ h'.Y}

variable [RoofLaw] [JourneyLaw] [StationLaw]

theorem run (p : Reach u) (i : h.Moon l) (i' : h'.Moon l') :
    (car H Ω l).Crossings (car H' Ω l') u :=
  JourneyLaw.cross rfl (StationLaw.funded H i Ω) (StationLaw.funded H' i' Ω) (arch p)

section S
variable [MicLaw] [DaylightLaw]
variable {d : Unit → ℕ} {a : Lab.Stencil Unit t.fx}
variable {P : h.tX.Pencil d a} {P' : h'.tX.Pencil d a}

theorem runS (p : Reach u) (q : Reach w) (i : h.Moon l) (i' : h'.Moon l')
    (j : (car H Ω l).JourneyS (car H' Ω l') u w (𝟙 _) P P')
    (g : White t.fx a)
    (e : safe H' Ω l') :
    safe H Ω l ∧ ((rack H Ω l).SOn P.arm).Square
      ((rack H' Ω l').SOn P'.arm) u (w.diag _) := by
  obtain ⟨s,h⟩ := (run p i i').S j (bright H Ω l P g) (pays H'.valid.gy q stop_reach) e
  rw [DMap.diag_id] at h
  exact ⟨s,Nick.posted_id.mp h⟩

theorem runBack [IsIso u] (p : Reach u) (q : Reach w) (i : h.Moon l) (i' : h'.Moon l')
    (j : (car H Ω l).JourneyS (car H' Ω l') u w (𝟙 _) P P')
    (b : Perch.Core.Back j.k)
    (g : White t.fx a) :
    safe H Ω l → safe H' Ω l' :=
  (run p i i').back j (bright H' Ω l' P' g) (pays H'.valid.gy stop_reach q) b (arch_back p)

end S

theorem runT (p : Reach u)
    {Z : DGCat.{0}} [Stable Z] {L : h.X ⟶ Z} {R : h'.X ⟶ Z}
    (q : Prices L R)
    {v : h.tY.Packet} {v' : h'.tY.Packet}
    (a : Load H Ω l v) (b : Load H' Ω l' v')
    (j : Nonempty ((car H Ω l).JourneyT (car H' Ω l') u L R v v')) :
    safe H Ω l → safe H' Ω l' →
    ((rack H Ω l).T v).Posted ((rack H' Ω l').T v') u L R :=
  (run p a.moon b.moon).T j.some a.hot b.hot q

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
