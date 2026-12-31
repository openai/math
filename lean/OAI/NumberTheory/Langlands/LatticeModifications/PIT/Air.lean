module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-! # Unit gauge: fees on swarms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

variable {I : Type} {M : Machine I} (s : Station I) (p : Lamps M)

abbrev air : Fog I := haze s.U (fun i => (p i).film)

variable [Serre.Available.{0}] {a b : Batch M.N}

abbrev airObj (a : Batch M.N) : (air s p).world :=
  (air s p).fuse.obj (glow p a)

theorem thin_iff_air (X : ∀ i, (p i).C) :
    Thin s p X ↔ IsZeroA ((air s p).fuse.obj X) :=
  (haze.isZero_obj s.U (fun i => (p i).film) X).symm

theorem subtle_iff_air {X : ∀ i, (p i).C} (S T : ∀ i, Sb (X i)) :
    Subtle s p S T ↔ (air s p).fuse.cut S ≤ (air s p).fuse.cut T :=
  (haze.cut_le s.U (fun i => (p i).film) S T).symm

abbrev Plate.airClaim {p : Lamps M} (P : Plate p) (r : Receipts M a) : Sb (airObj s p a) :=
  (air s p).fuse.cut (P.claim r)

namespace Tape

variable (f : Tape M a b)

abbrev airMap : Mor (airObj s p a) (airObj s p b) :=
  (air s p).fuse.map (f.map p)

theorem neutral_iff_air :
    f.Neutral s p ↔ (f.airMap s p).IsIso := by
  rw [airMap, Mor.isIso_iff, Fog.map_monic_iff, Fog.map_epic_iff,
    haze.cost_eq, haze.cost_eq]
  rfl

variable {p} (P Q : Plate p)

theorem sends_iff_air :
    f.Sends s P Q ↔
      ∀ u v, Receipts.Valid s.U u → Receipts.Valid s.U v →
        (f.airMap s p).push (P.airClaim s u) ≤ Q.airClaim s v := by
  simp only [Sends, subtle_iff_air, Fuse.cut_push]

theorem fills_iff_air :
    f.Fills s P Q ↔
      ∀ u v, Receipts.Valid s.U u → Receipts.Valid s.U v →
        Q.airClaim s v ≤ (f.airMap s p).push (P.airClaim s u) := by
  simp only [Fills, subtle_iff_air, Fuse.cut_push]

end Tape

namespace Viewer

abbrev airObj (v : Viewer M) (a : Batch M.N) := PIT.airObj s v.lamp a

variable (v : Viewer M)

abbrev airMap (f : MX M a b) : Mor (v.airObj s a) (v.airObj s b) :=
  (air s v.lamp).fuse.map (v.map f)

theorem tape_airMap (f : MX M a b) :
    (f.tape v.mask).airMap s v.lamp = v.airMap s f := rfl

theorem airMap_zero (a b) : v.airMap s (0 : MX M a b) = 0 := by
  rw [airMap, funext (v.map_zero a b), Fuse.map_zero]

theorem airMap_id (a) : v.airMap s (MX.id M a) = aid _ := by
  rw [airMap, funext (v.map_id a), Fuse.map_aid]

theorem airMap_add (f g : MX M a b) : v.airMap s (f+g) = v.airMap s f + v.airMap s g := by
  unfold airMap
  rw [funext (v.map_add f g), Fuse.map_add]

theorem airMap_seq {c} (f : MX M a b) (g : MX M b c) :
    v.airMap s (f.seq g) = v.airMap s f ≫ₐ v.airMap s g := by
  unfold airMap
  rw [funext (v.map_seq f g), Fuse.map_seq]

theorem airMap_same {f g : MX M a b} (h : f.Same s.U g) :
    v.airMap s f = v.airMap s g :=
  (air s v.lamp).map_congr <| h.mono fun i hi => by
    simp only [map, MX.glow, MX.fire, hi]

end Viewer

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
