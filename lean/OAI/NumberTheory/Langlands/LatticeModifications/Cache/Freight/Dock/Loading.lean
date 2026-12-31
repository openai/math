module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Haze

/-! Static test packet loading at prescribed width. -/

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

abbrev Sunday (F : Face) (s : ℕ → ℕ) := F.daylot s

variable (P : h.tY.Pencil (Sunday t.fy s).degree ((Sunday t.fy s).stencil t.fy))

abbrev pack (ν : Qty) : h.tY.Packet :=
  P.f.obj (Probe.bundle _ (fun c => ν c))

theorem loaded [DaylightLaw] (Ω : M) {l} (e : h.Moon l)
    {ν} (w : t.fy.supports ν) (i : Open σ.right (l.width + ν)) :
    Load H Ω l (pack P ν) ∧ width h (pack P ν) = ν := by
  have k : width h (pack P ν) = ν := (DaylightLaw.lighted H Ω).hit P w
  refine ⟨⟨e,?_,P.rank _⟩,k⟩
  change Open σ.right (l.width + width h (pack P ν))
  rwa [k]
