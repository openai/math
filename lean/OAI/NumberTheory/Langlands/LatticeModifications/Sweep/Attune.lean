module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Twirl
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Motor

/-!
# Sounding the joint cone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {d : ℕ} {X : Dial}

abbrev Sonar.head (s : Sonar d X) : axle d X.C ⟶ axle d (axle d s.C) :=
  pipe d s.see ≫ twirl d s.C

def Sonar.headTap (s : Sonar d X) (u : ℚ) :
    s.head.h ⋙ tap d (axle d s.C) u ≅ (s.listen u).h :=
  mapTapIso _ _ _ <| by
    rw [Sonar.head, Category.assoc, twirl_tap]
    exact (DMap.diag_comp ..).symm

variable [PricingAPI]
  {b : Book} {w : Watch} {t : ℝ} {y : ℚ} {p f e h : ℝ}

section

variable {C : DGCat.{0}} [Stable C]

/-- Static tests recorded up to iso with actual evaluations in the slot. -/
private lemma prepare_aux (D : Drum C)
    (book : b.Ready d)
    {W : TriCat.{0}} (F : W ⥤ (axle d C).triCat)
    (exact : TriCat.Exact F)
    (listen : ℚ → W ⥤ C.triCat) (sq : ∀ u, F ⋙ tap d C u ≅ listen u)
    {A B K : W} {β : A ⟶ B} {g : B ⟶ K} (tri : W.tri β g)
    (ty : t ≤ y) (yt : (y:ℝ) ≤ t + w.r) (hf : activeFloor p f)
    (target : ∀ u : ℚ, |↑u - t| ≤ 7*w.r →
      D.P.Icc (p - 2/25) (p + 2/25) ((listen u).obj B))

    (mass : ∀ u : ℚ, |↑u - t| ≤ 7*w.r →
      D.P.mass ((listen u).obj B) ≤ h)
    (source : ∀ u : ℚ, |↑u - t| ≤ 7*w.r → y ≤ u →
      D.P.Ge (p - 2/25) ((listen u).obj A))
    (start : miss D.P f ((listen y).map β) ≤ e) :
    Prepare (D.sound d (w.spot d t)) (F.obj B) (F.obj K) p
      (b.turn w d t * e) (b.turn w d t * h) := by
  have st : Static (D.slot d) w t y (F.map β) p f e h := by
    constructor
    · intro u a
      exact ⟨fun _ hh => D.P.high_iso ((target u a).1 hh) ((sq u).symm.app _),
        D.P.low_iso (target u a).2 ((sq u).symm.app _)⟩
    · intro u a
      exact (D.P.mass_iso ((sq u).app _)).le.trans (mass u a)
    · intro u a l
      exact fun _ hh => D.P.high_iso (source u a l hh) ((sq u).symm.app _)
    · exact (miss_square _ _ ((sq y).symm.hom.naturality β)).le.trans start
  exact st.prepare ty yt hf (exact tri) (book D)
end


variable {s : Sonar d X}
  {A B K : (axle d X.C).Obj} {β : A ⟶ B} {g : B ⟶ K}

lemma Sounding.prepare [ComparisonAPI]
    (hs : Sounding s w t y β p f e h) (book : b.Ready d)
    (tri : (axle d X.C).triCat.tri β g) :
    Prepare (s.base.echo d I (w.spot d t))
      ((pipe d s.see).obj B) ((pipe d s.see).obj K) p
      (b.turn w d t * e) (b.turn w d t * h) := by
  have hh := prepare_aux (s.base.loop d I) book (W := (axle d X.C).triCat) s.head.h s.head.exact
    (fun u => (s.listen u).h) s.headTap tri hs.ty hs.yt hs.floor
    hs.target hs.mass hs.source hs.start
  apply (Prepare.display (display_twirl s.base d I (w.spot d t))).mp
  exact hh.iso (DMap.objComp _ _ _) (DMap.objComp _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
