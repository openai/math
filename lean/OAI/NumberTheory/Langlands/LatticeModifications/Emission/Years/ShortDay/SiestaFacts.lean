module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# Short day facts (compare `Age.AgeFacts`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d : Deck U} {F : Face} {m : T.Records}
namespace ShortDay
variable (h : x.ShortDay U p s d F m)
include h

lemma aboard : Aboard (m.station U F) (x.lamp m) where
  toAdjusted := Theme.Records.adjusted h.decks
  furnished i := (h.lamp i).toFurnished
  bound := ⟨_,.of_forall fun i => (h.lamp i).unit.le⟩
  positive := h.bright
  full i := (h.lamp i).toFull

lemma floor : unitFloor (m.station U F) (x.lamp m) :=
  ⟨_,one_pos,.of_forall fun i => (h.lamp i).unit.ge⟩

lemma basic : (x.edict m U F).Basic := by
  apply Theme.Scenery.Valid.decree_basic h.scenery h.decks
  exact .of_forall (fun i =>
    ⟨{ id := fun _ => trivial
       assoc := fun _ _ _ => ⟨trivial,trivial⟩
       left := fun _ => ⟨trivial,trivial⟩
       right := fun _ => ⟨trivial,trivial⟩
       braid := fun _ _ => ⟨trivial,trivial⟩
       zero := fun _ _ _ => trivial
       add := fun _ _ => trivial
       smul := fun _ _ => trivial
       seq := fun _ _ _ => trivial
       whisk := fun _ _ => trivial },Guard.safeRank_any (x i).lamp.eye⟩)

/-- Ray through any positive direction, satisfying both raw stock and the
one-car coupon license. -/
theorem ray {z} (hz : (x.edict m U F).head.cone.Pos (Lab.qr z)) :
    ∃ w, F.Sunray w ∧ (x.edict m U F).head.lab (w.path (I := I) 1) = z := by
  have zpos (c : F) : 0 < z c := by
    have : (0 : ℝ) < ↑(z c) := hz c
    exact_mod_cast this
  refine ⟨F.extend z,
    ⟨F.supports_extend z, Face.extend_nonneg (fun c => (zpos c).le), fun e => ?_⟩, ?_⟩
  · obtain ⟨c,hc⟩ := h.nonempty
    exact (zpos ⟨c,hc⟩).ne (congrFun (show 0 = z by simpa [e] using F.pack_extend z) _)
  · change F.pack ((1:ℚ) • F.extend z) = _
    rw [one_smul,F.pack_extend]

