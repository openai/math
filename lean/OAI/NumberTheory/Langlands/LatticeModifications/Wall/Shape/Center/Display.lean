module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mirror

/-!
# Showplace as incidence test
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open Profile Mosaic

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {A : Type} [CommRing A] (s : c.Charts A)
  (f : A →+* F.W) (g : c.Masks F.W)
  {d : ℝ}

local notation "r" => RingHom.comp (F.sieve t d) (F.ashore d)

public lemma showplace_iff_exists (hd : 0 < d) {x : C.Strings} :
    x ∈ c.showplace C t h s f g d ↔
    ∃ v, c.Mirrors t d x v ∧ Cast.slide (Pose.map r g⁻¹) v ∈ s.troupe ((r).comp f) := by
  constructor
  · rintro ⟨y, hy⟩
    have hm := c.mirrors_enact C t h d s.levels (g * s.pose f y)
    change c.Mirrors t d (c.face _ _ _ s f g y) _ at hm
    rw [Mirrors, ← (c.near_display d hd _ _).mp hy] at hm
    exact ⟨_, hm, (c.showplace_iff C t h s f g hd hm).mp ⟨y, hy⟩⟩
  · rintro ⟨_, hm, hd'⟩
    exact (c.showplace_iff C t h s f g hd hm).mpr hd'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
