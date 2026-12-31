module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.CrossNow
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.SaddleLaw
import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag

/-! # Local freedom of moons -/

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
variable [RoofLaw] [JourneyLaw] [StationLaw]
variable [MicLaw] [DaylightLaw] [TicketLaw]

variable {H : h.Listed p s σ r} {Ω : M} {l l' : Aglet I}

lemma swap (i : h.Moon l) (i' : h.Moon l') (w : l.width = l'.width)
    (e : safe H Ω l') {d : Unit → ℕ} {a}
    (P : h.tX.Pencil d a) (g : White t.fx a) :
    safe H Ω l ∧
    ((rack H Ω l).SOn P.arm).Square ((rack H Ω l').SOn P.arm) (𝟙 _) (𝟙 _) := by
  have t := (TicketLaw.own H Ω).S i i' w P (bright H Ω l P g)
  simpa only [DMap.diag_id] using runS stop_reach stop_reach i i' t.some g e

lemma secure (i : h.Moon l) (e : safe H Ω l) : ready H Ω l.width := by
  intro l' i' w
  obtain ⟨_,g,⟨v⟩⟩ := seekPens H Ω
  exact (swap i' i w e v g.white).1

variable [SaddleLaw]

theorem park (H : h.Listed p s σ r) (Ω : M) : Park H Ω where
  secure := secure
  S {_ _} i i' w e {_ _} P g := (swap i i' w e P g).2
  T a b w :=
    let p := (plus_linked H.valid).reach
    runT (u := 𝟙 h.X) (L := bridge h) (R := bridge h)
      stop_reach (pays H.valid.gz p p) a b ((TicketLaw.own H Ω).T a b w)
  fitting {c} H' w {l v} a e e' :=
    let p := (SaddleLaw.stretch_linked (fitting_enlarges H.valid H'.valid w)).reach
    let b : Load H' Ω l v := ⟨a.moon,a.hot,a.rank⟩
    Nick.posted_id.mp
      (runT (u := Gear.fitting h c) (Z := (refit h c).X)
        (L := Gear.fitting h c) (R := 𝟙 _) p (pays H'.valid.gx p stop_reach) a b
        ((TicketLaw.own H Ω).fitting H' w a) e e')

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
