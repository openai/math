module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Jacquard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch

/-!
# Loom: solver specification

Only fixed widths. No restriction on guessed dimensions
or wide set here; these enter when `Switching` is established.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo

class Loom : Prop where
  drifts [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
    {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}
    {S T : Finset ℕ} {x y : Qty}
    {Z : Type} {r : Recipe U (e.lamp m) Z} {wide : Qty → Prop}
    (h : Tide.Ready U p d t m)
    (o : Orientation t S T) (s : Switching (m.station U t.face) t r wide)
    (w : wide (x+y)) :
    Drifts (m.station U t.face) r S T x y
  jacquard
    {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
    {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}
    {S T : Finset ℕ} {x y : Qty}
    (h : Tide.Ready U p d t m)
    (o : Orientation t S T)
    (wx : (t.face.onSlots S).White x) (wy : (t.face.onSlots T).White y) :
    Jacquard (e.harbor U t.face m) S T x y

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
