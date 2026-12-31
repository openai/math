module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Loads
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sew
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicLaw

/-! # High width geometry -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Cuisine Probe Drape Filter
open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}

/-- Wide-lit geometry at a configuration. -/
structure Lighted (H : h.Listed p s σ r) (Ω : M) : Prop where
  rayX : ∃ L, Ray t.fx s L
  rayY : ∃ L, Ray t.fy s L
  highX (l : Aglet I) {d : Unit → ℕ} {a} (w : White t.fx a)
    (P : h.tX.Pencil d a) (v : h.seed) :
    ∀ᶠ i in lineHigh d, (car H Ω l).HotX v (P.f.obj i)
  highY {l} (u : h.Moon l) {d : Unit → ℕ} {a} (w : White t.fy a)
    (P : h.tY.Pencil d a) :
    ∀ᶠ i in lineHigh d, (car H Ω l).HotY (P.f.obj i)
  hit (P : h.tY.Pencil (t.fy.daylot s).degree ((t.fy.daylot s).stencil t.fy))
    {ν : Qty} (w : t.fy.supports ν) :
    width h (P.f.obj (bundle _ (fun c => ν c))) = ν

omit [Serre.Available] in
lemma Ray.white {F s L} (g : Ray F s L) : White F (L.stencil F) :=
  ⟨rfl,g.pos⟩

class DaylightLaw : Prop where
  lighted {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    (H : h.Listed p s σ r) (Ω : M) :
    Lighted H Ω
  sunny {F a} : White F a → Sunny a

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
