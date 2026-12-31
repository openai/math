module

public import OAI.NumberTheory.Langlands.LatticeModifications.Optics
public import OAI.NumberTheory.Langlands.LatticeModifications.Alloy
public import OAI.NumberTheory.Langlands.LatticeModifications.Observer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Reckoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome.TradesFull.TradeFull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Follows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Earnings

The summit-account properties for obtaining chooser estimates
from estate geometry.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Filter _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

namespace Summit
variable (σ : Summit t Ω)

abbrev waves (i) := fun w => (σ.X i).farm.hrz (-t.air.shape.signed w)


lemma Selected.usable {σ : Summit t Ω} {u : σ.O.Sale}
    (h : σ.Selected u) (r : σ.Revered) (k : Crown t.D) :
    (σ.eagle k).Usable u := by
  obtain ⟨_,v,rfl⟩ := h
  exact r.usable k v.toAverage

variable [Vent]

structure Earns : Prop where
  sound : σ.Sound
  revered : σ.Revered
  reads : σ.Reads
  follows (i) : Farm.Follows σ.A.D (fun ν => σ.crop ν i)
  surplus {ν} : σ.A.D.Balanced ν → ∀ (i) {n}, t.fan.P ≤ n →
    (σ.X i).dome.TradesFull (σ.waves i) (t.air.season n) (σ.crop ν i) (σ.A.D.weight ν)

variable {σ}

lemma Earns.reckoning (h : σ.Earns) {I : Type*} {f : Filter I} {ν} {seq : I → _}
    (hν : σ.A.D.Balanced ν)
    (b : ∀ᶠ n in f, σ.A.D.Balanced (seq n))
    (lim : ∀ g, Tendsto (fun n => seq n g) f (𝓝 (ν g))) :
    Bunker.Reckoning f (σ.L ∘ seq) (σ.L ν) := by
  refine ⟨b.mono (fun _ => h.sound.paid), h.sound.paid hν, fun i ls test => ?_⟩
  obtain ⟨g,hg⟩ := (h.follows i).probe ls test
  rw [hg _ hν]
  exact (lim g).congr' (b.mono fun _ hn => (hg _ hn).symm)

end Summit

def Sovereign.Prosperous [Vent] (b : Sovereign) :=
  b.Every fun σ => σ.Earns

end OAI.NumberTheory.Langlands.LatticeModifications
