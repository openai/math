module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Powered Radio

At constant meter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone
open Filter Mirror
open scoped Ac ENNReal


namespace Radio

open CategoryTheory.Langlands

open Hum

variable {I : Type} {g : I → Gear} {U : UFrame I}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {k : ∀ i, Clef (g i) (C i)} {v : Viewport U}
    {P : Wire g} {X : Aerial C} (x : Radio k v P X)

variable [∀ i, Subsingleton (Eval (C i))]

@[instance_reducible]
def power (D : Wire g) (h : Light D) : Radio k v (pair P D) X where
  B := pair x.B D
  tuner i := (x.tuner i).power (D i) (h i)
  q i := x.q i ▷ₐ D i
  split := by
    filter_upwards [x.split] with i hi
    obtain ⟨s, hs⟩ := hi
    refine ⟨s ▷ₐ D i, ?_⟩
    rw [← wr_seq, hs]
    exact tMap_aid ..
  fits := x.fits

variable {D : Wire g} (h : Light D)

lemma unit_power (i) : (x.power D h).target.unit i = x.target.unit i :=
  congrArg (X.unit i * ·) ((x.tuner i).power_rank (h i))

lemma meter_power : (x.power D h).meter = x.meter :=
  funext fun i => congrArg (v.width i * ·) (x.unit_power h i)

lemma pull_power (a : Cut P) :
    (x.power D h).pull (carry a D) = carry (x.pull a) D :=
  funext fun i => ((g i).c.comap_wr (a i) (x.q i) (D i)).symm

end Radio

end OAI.NumberTheory.Langlands.LatticeModifications.Tone
