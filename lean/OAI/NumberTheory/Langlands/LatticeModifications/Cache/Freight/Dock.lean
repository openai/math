module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.TwinBeach
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Sounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Loads

/-! The twin freight dock. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Gear Stereo
open _root_.CategoryTheory
namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  (H : h.Listed p s σ r)

abbrev pair : Atoll x U m t.fx t.fy h.A h.B r (Open σ.left) (Open σ.right) :=
  let b := sounding (r := r) (σ := σ) H.valid H.good (blade H.toReady)
  { b with
    add u v := b.add u.1 v.1
    wl u := b.wl u.1
    wr u := b.wr u.1 }

abbrev home (Ω : M) (l : Aglet I) : Haven K I M :=
  ⟨_,x,U,t.fx,t.fy,m,h,car H Ω l,pair H⟩

/-- No moon used in extracting these two wharves. -/
abbrev base := home H ⊥ ⟨fun _ => ∅, 0⟩

abbrev L : Wharf K I M := (base H).L
abbrev R : Wharf K I M := (base H).R
abbrev rigL : (L H).Rig false := (base H).rigS H.valid.layout
abbrev rigR : (R H).Rig true := (base H).rigT H.valid.layout

theorem soundL : (L H).Sound :=
  let ⟨_,a,b,_⟩ := H.age
  let ⟨_,u,_⟩ := H.live
  ⟨⟨_,u⟩,a.aboard,b.aboard⟩

theorem soundR : (R H).Sound :=
  ⟨(soundL H).count.symm,(soundL H).right,(soundL H).left⟩
