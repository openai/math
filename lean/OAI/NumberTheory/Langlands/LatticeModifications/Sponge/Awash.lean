module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Burn

/-!
# Single-mask, single-width physical gate

Healthy-node interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable [Serre.Available.{0}] {Z : Type}

structure Awash (U : UFrame I) (p : e.Buttons) (d : ℕ → ℕ) (t : Twin)
    (m : L.Records) (r : Recipe U (e.lamp m) Z)
    (S T : Finset ℕ) (x y : Qty) : Prop where
  ready : Tide.Ready U p d t m
  orient : Orientation t S T
  wx : (t.face.onSlots S).White x
  wy : (t.face.onSlots T).White y
  switching : ∃ w, Switching (m.station U t.face) t r w ∧ w (x+y)

variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}
variable {r : Recipe U (e.lamp m) Z} {S T : Finset ℕ} {x y : Qty}
variable (h : Awash U p d t m r S T x y)
variable [Loom]
include h

lemma Awash.jac : Jacquard (e.harbor U t.face m) S T x y :=
  Loom.jacquard h.ready h.orient h.wx h.wy

lemma Awash.drift : Drifts (m.station U t.face) r S T x y := by
  obtain ⟨_,s,w⟩ := h.switching
  exact Loom.drifts h.ready h.orient s w

lemma Awash.burn {z : Z} {q δ : ℝ} (hq : 0 < q)
    (b : Burner (m.station U t.face) r z S T x y q δ) :
    PG (m.station U t.face) r z S T x y q δ :=
  Burner.pg h.jac.fabric h.drift hq b

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
