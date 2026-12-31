module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Sat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Fair.Tranquil

/-! # Single pulse from a strip -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open scoped Ac
open PIT Supply Filter Cuisine Emission Tube Antennas Gear Stereo _root_.CategoryTheory
open scoped Stores

namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  {H : h.Listed p s σ r}

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
  {n : T.Records} {h' : Perch y V t.fx t.fy n}
  {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
  {H' : h'.Listed q s σ r'}
  {π : U.Branch V} {k : Shift x π y}

open Soar Haven
namespace Aloft
variable (f : Gear.Fly H H' k) [Stores]
  {D E : Unit → ℕ} {a : Lab.Stencil Unit t.fx} {b : Lab.Stencil Unit t.fy}
  {j : LensDial (viewX h h' k) D a} {u : LensDial (viewY h h' k) E b}
  (w : Drum (c := airL f) j u)

abbrev blank : Projector.Strip w.band (Batch.unit _) (Batch.unit _) where
  pkt i h := .single ⟨0,_,_,(w.band.foot i h).lens.unit⟩
  left _ _ := rfl
  right _ _ := Eventually.of_forall fun _ => rfl

theorem launch (g : Fair (c := airL f) j u)
    (Ω : M) {l : Aglet I} (e : h.Moon l) {P : (L H).Parcel} {Q : (L H').Parcel} (ribbon : w.Slip P Q)
    (e₀ : P.val.tag.width = Q.val.tag.width) {v v'}
    (e₁ : (L H).On v P) (e₂ : (L H').On v' Q)
    {t} (hv : v = (airL f).left t) (hv' : v' = (airL f).right t) :
    let h₀ := home H Ω l
    let h₁ := home H' Ω (nextMoon f l)
    Nonempty (Pulse w.play.gate
      (h₀.b.post (Soar.flute (c := airL f) j u) false v P h₀.t.sat)
      (h₁.b.post (Soar.flute' (c := airL f) j u) false v' Q h₁.t.sat)) := by
  intro h₀ h₁
  subst v v'
  obtain ⟨m₀⟩ := h₀.nudge_proxyS (r := rigL H) e g.calm
  obtain ⟨m₁⟩ := h₁.nudge_proxyS (r := rigL H') (moon f e) g.calm'
  have pitch : Pitch (airL f) t P Q h₀.sat0 := ⟨e₁,e₂,e₀,h₀.proxy_grow e⟩
  exact ⟨(Soar.ring w g ribbon pitch).adjust (m₀.slip e₁) (m₁.slip e₂)⟩
