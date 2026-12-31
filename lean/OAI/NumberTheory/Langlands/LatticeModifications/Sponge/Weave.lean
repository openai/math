module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Restarts
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Joined

/-!
# Beat construction in a Year era
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}

variable {S T : Finset ℕ}

/-- The restricted-slot face of a full-face station sees the same
grammar as the corresponding unary station (up to `starts`). -/
lemma onSlots_restart (U : UFrame I) (m : L.Records) {F G : Face}
    (eq : F.onSlots S = G) :
    Restarts ((m.station U F).onSlots S) (m.station U G) := by
  subst G
  rfl

variable (h : Tide.Ready U p d t m)
variable {X Y : Batch (e.machine m).N} {x y : Qty} {a b : ℝ}
variable {n : I → Marker} {u v : I → Qty}
include h

theorem weave (o : Orientation t S T)
    {F G : Face} (fx : t.face.onSlots S = F) (fy : t.face.onSlots T = G)
    (hm : ∀ᶠ i in U.f, (n i).slots = t.face.slots)
    (l : Swell (e.machine m) (m.station U F) x X u (Slots.markers n S) a)
    (r : Swell (e.machine m) (m.station U G) y Y v (Slots.markers n T) b) :
    Beat (e.machine m) (m.station U t.face) S T x y a b X Y ∧
      Swell (e.machine m) (m.station U t.face) (x+y) (X.mul Y) (u+v) n (a*b) := by
  have L := (onSlots_restart U m fx).symm.swell l
  have R := (onSlots_restart U m fy).symm.swell r
  have bis : Bisects (m.station U t.face) S T := o.bisects h.good rfl
  have LR := join_swell bis rfl (o.nonempty h) (o.flip.nonempty h) hm L R
  exact ⟨⟨⟨_,_,L⟩, ⟨_,_,R⟩, _, _, _, LR⟩, LR⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
