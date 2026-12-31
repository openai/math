module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI

/-!
# Chart base change
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

namespace Profile
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Chart

variable (s : P.Chart a A) (f : A →+* B)

/-- Base change of a chart, retaining levels and indeterminates. -/
def baseChange : P.Chart a B where
  levels := s.levels
  I := s.I
  fin := s.fin
  poly := Pose.map (MvPolynomial.map f) s.poly

lemma pose_baseChange (g : B →+* C) (x : s.I → C) :
    (s.baseChange f).pose g x = s.pose (g.comp f) x := by
  have e : (MvPolynomial.eval₂Hom g x).comp (MvPolynomial.map f) =
      MvPolynomial.eval₂Hom (g.comp f) x := by ext <;> simp
  unfold pose
  rw [←e,Pose.map_comp]
  rfl

lemma troupe_baseChange (g : B →+* C) :
    (s.baseChange f).troupe g = s.troupe (g.comp f) := by
  unfold troupe
  congr 1
  funext x
  erw [pose_baseChange]; rfl

lemma Proper.baseChange {s : P.Chart a A} (h : s.Proper) :
    (s.baseChange f).Proper := by
  intro R K _ _ _ _ _ _ g
  rw [troupe_baseChange,troupe_baseChange,RingHom.comp_assoc]
  exact h _

lemma Full.baseChange {s : P.Chart a A} (h : s.Full) :
    (s.baseChange f).Full := by
  intro R _ _ g
  rw [troupe_baseChange]
  exact h _

end Chart

lemma Marker.Fits.baseChange {z : P.Marker a A} {s : P.Chart a A} (h : z.Fits s)
    (f : A →+* B) :
    (z.baseChange f).Fits (s.baseChange f) := by
  intro R i
  rw [Chart.troupe_baseChange]
  let : IsLocalRing (AG.restrictAlg f R) := i
  exact h (AG.restrictAlg f R)

end Profile

namespace Wall.Shape.Center

open Profile

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {A B : Type} [CommRing A] [CommRing B] (s : c.Charts A)
  (f : A →+* B) (g : B →+* F.W) (u : c.Masks F.W)

lemma face_baseChange (x : s.I → F.W) :
    c.face C t h (s.baseChange f) g u x = c.face C t h s (g.comp f) u x := by
  unfold face
  rw [Chart.pose_baseChange]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma showplace_baseChange :
    c.showplace C t h (s.baseChange f) g u = c.showplace C t h s (g.comp f) u := by
  funext d
  unfold showplace
  simp only [face_baseChange]
  rfl

end Wall.Shape.Center

end OAI.NumberTheory.Langlands.LatticeModifications
