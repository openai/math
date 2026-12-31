module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.CropWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Keeping the Era bare receipt on a restricted patch

Crop preserves a `Tide.Active` or `Async` mask recipe. Thus we can invoke
the usual air-lens movement for a global receipt cropped before transit.
Here only the two slots and joint bare renewal routes;
for paid routes see `Treaty`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Stereo Emission
open scoped Ac

variable [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (C : Worth.Patch S)
  {I : Type}

section

variable {M : Machine I} {s : PIT.Station I} {p : Lamps M}
  {r : Recipe s.U p (Worth.Mask S)} {W : Qty → Prop}

theorem Live.crop (h : Live s r W) : Live s (r.crop C) W := by
  obtain ⟨_,g,c⟩ := h
  exact ⟨_, g.crop C, fun Ω => c (C.crop Ω)⟩

theorem Switch.crop {firm node} (h : Switch s r W firm node) :
    Switch s (r.crop C) W firm node :=
  fun w a b e Ω => h w a b e (C.crop Ω)

end

variable {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} [U.CI] {m : T.Records}
  {r : Recipe U (x.lamp m) (Worth.Mask S)}
  {t : Twin} {σ : Strait t}

private theorem bare {G} (sub : G ⊆ t.face)
    (h : Live (m.station U t.face) r σ.Wide)
    (v : r.Lasts (m.station U t.face) (x.viewer m) σ.Wide
      (dry (m.station U G) (x.viewer m))) :
    (r.crop C).Lasts (m.station U t.face) (x.viewer m) σ.Wide
      (dry (m.station U G) (x.viewer m)) := by
  obtain ⟨_,g,_⟩ := h
  have : (m.station U t.face).U.CI := ‹U.CI›
  intro pin
  exact (v pin).crop C g
    (fun _ _ pose => pose.1)
    (fun _ _ p _ w => w.add (p.1.supports.mono sub) p.1.nonneg)
    (fun _ _ _ _ ok => ok.2.1.enlarge ⟨rfl,rfl,sub⟩)

theorem Active.crop (h : Active σ m r) : Active σ m (r.crop C) where
  live := h.live.crop C
  kept :=
    { left := bare C Finset.subset_union_left h.live h.kept.left
      right := bare C Finset.subset_union_right h.live h.kept.right
      both := bare C (fun _ => id) h.live h.kept.both }
  switching := Switch.crop C h.switching

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
