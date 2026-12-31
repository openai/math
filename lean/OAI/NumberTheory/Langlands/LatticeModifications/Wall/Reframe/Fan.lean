module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.SpacePullback

/-! Fanning slices by gauge wings. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape

variable {R : Roster} {S : Shape R} {X Y Z W : Space R.k}

namespace Reframe

open Langlands

abbrev Raw (S : Shape R) (l : ℕ∞) (X : Space R.k) := Reframe l (S.zeroInput X)

variable {l n : ℕ∞} (P : Raw S l X) (Q : Raw S n Y)
variable (m : ℕ) [NeZero m]

/-- Spread out by wings, using the inverse actor so that solving for
the original point tests precisely the `flight` tail. -/
def fan (f : Z ⟶ X) : prod Z (S.loft m) ⟶ X where
  app z := P.act _ (f.app z.1) (wing_fits l z.2).inv
  naturality := by
    intro A B r z
    erw [map_act]
    refine P.act_congr ?_ (f.naturality r z.1)
    rw [map_inv,map_wingActor]
    rfl

def nozzle (f : Z ⟶ X) : prod Z (S.loft m) ⟶ P.gd.arr where
  app z := ⟨f.app z.1,_,(wing_fits l z.2).inv⟩
  naturality _ _ := Arrow.ext (f.naturality ..)
    ((map_inv ..).trans (congrArg Inv.inv (map_wingActor ..))).symm

lemma nozzle_src (f : Z ⟶ X) :
    P.nozzle m f ≫ P.gd.src = prod.fst ≫ f := rfl

lemma nozzle_tgt (f : Z ⟶ X) :
    P.nozzle m f ≫ P.gd.tgt = P.fan m f := rfl

variable {m}

omit [NeZero m] in
lemma origin_zero {A : R.Alg} :
    (S.loftOrigin m).app (A := A) () = loft.zero :=
  Subtype.ext (funext fun _ => map_zero _)

lemma fan_origin (f : Z ⟶ X) (z : W ⟶ Z) :
    prod.lift z (toPt _ ≫ S.loftOrigin m) ≫ P.fan m f = z ≫ f := by
  refine hom_ext fun A y => ?_
  exact (P.act_congr (show (wingActor l ((S.loftOrigin m).app (A := A) ()))⁻¹ = 1 from by
    rw [origin_zero,wingActor_zero,inv_one]) rfl).trans (P.act_one _)

variable {A : R.Alg}

def recover (w : S.loft m A) (x : X A) : X A :=
  P.act _ x (wing_fits l w)

lemma fan_eq (f : Z ⟶ X) (z : prod Z (S.loft m) A) (x : X A) :
    (P.fan m f).app z = x ↔ f.app z.1 = P.recover z.2 x := by
  constructor
  · rintro rfl
    exact (P.act_inv.symm.trans (P.act_congr (h := (wing_fits l z.2).inv.inv)
      (inv_inv _) rfl))
  · intro e
    exact (P.act_congr (k := (wing_fits l z.2).inv) rfl e).trans P.act_inv

variable {P Q} {u : X ⟶ Y}

lemma lower_wingActor (h : n ≤ l) (w : S.loft m A) :
    Actor.lower h (wingActor l w) = wingActor n w :=
  congrArg (fun r => Changes.map r (oar w))
    (show (JetRing.lower h).comp JetRing.of = JetRing.of from RingHom.ext (JetRing.lower_of h))

lemma Equivariant.recover (hu : P.Equivariant Q u) (w : S.loft m A) (x : X A) :
    u.app (P.recover w x) = Q.recover w (u.app x) :=
  (hu.action ..).trans (Q.act_congr (lower_wingActor ..) rfl)

variable (m)

lemma Equivariant.fan (hu : P.Equivariant Q u) (f : Z ⟶ X) :
    P.fan m f ≫ u = Q.fan m (f ≫ u) :=
  hom_ext fun _ _ => (hu.action ..).trans (Q.act_congr
    ((map_inv ..).trans (congrArg Inv.inv (lower_wingActor ..))) rfl)

/-- The fanned square remains cartesian. -/
lemma Equivariant.fan_pb (hu : P.Equivariant Q u)
    {f : Z ⟶ X} {g : W ⟶ Y} {v : Z ⟶ W}
    (s : IsPullback f v u g) :
    IsPullback (P.fan m f) (prod.lift (prod.fst ≫ v) prod.snd) u (Q.fan m g) := by
  apply isPullback_of_app
  · rw [hu.fan m f,s.w]
    rfl
  · rintro A ⟨z,w⟩ ⟨z',w'⟩ e h
    change (_,_) = (_,_) at h
    obtain ⟨hv,rfl⟩ := Prod.mk.inj h
    refine Prod.ext (s.app_ext ?_ hv) rfl
    exact ((P.fan_eq ..).mp e).trans ((P.fan_eq f (z',w) _).mp rfl).symm
  · rintro A x ⟨z,w⟩ h
    have e := ((Q.fan_eq ..).mp h.symm).symm
    rw [← hu.recover] at e
    obtain ⟨y,hy,hz⟩ := s.exists_app _ _ e
    exact ⟨(y,w), (P.fan_eq ..).mpr hy, Prod.ext hz rfl⟩

end Reframe

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
