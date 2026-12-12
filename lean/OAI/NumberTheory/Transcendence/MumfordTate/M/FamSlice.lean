module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamGeometry
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Pullback of slices of a tame family -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace CategoryTheory.IsPullback

lemma bijOn_pt {P X Y Z : Scheme.{0}} {R : Type} [CommRing R]
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) (y : Y.pt R) :
    Set.BijOn a.pt {x | b.pt x = y} {x | f.pt x = g.pt y} := by
  refine ⟨fun x hx ↦ (sq.pt_comm x).trans (congrArg g.pt hx), ?_, ?_⟩
  · exact fun x (hx : _ = y) x' (hx' : _ = y) he => sq.pt_ext he (hx.trans hx'.symm)
  · exact fun x hx => ⟨sq.ptLift x y hx, sq.ptLift_snd .., sq.ptLift_fst ..⟩

end CategoryTheory.IsPullback

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Slice

variable {F : Farm} {G : TameFamily F} {T T' : Scheme.{0}} {u : T' ⟶ T}
variable {Y : SFT T} {Y' : SFT T'}

@[expose] def baseChange (A : G.Slice Y) (a : SFT.Cart u Y' Y) : G.Slice Y' where
  g := A.g.comp ⟨u.pt, u.continuous_pt⟩
  map := a.hom ≫ A.map
  bij t := by
    simp only [Scheme.pt.pt_comp]
    exact (A.bij _).comp (a.pb.bijOn_pt t)
  closed := by
    refine MorphismProperty.of_isPullback (f := prod.map u (𝟙 _)) (f' := a.hom) ?_ A.closed
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_prod_fst_with_id u F.X.X).flip
    · rw [prod.lift_fst, prod.lift_fst]; exact a.pb
    · apply prod.hom_ext <;> simp
  smooth := MorphismProperty.of_isPullback a.pb A.smooth
  dim x := by have := A.smooth; rw [Scheme.Hom.rdim_baseChange a.pb, A.dim]
  snc := by
    simpa [Scheme.IdealSheafData.comap_comp] using A.snc.baseChange a.pb

lemma baseChange_g (A : G.Slice Y) (a : SFT.Cart u Y' Y) :
    (A.baseChange a).g = A.g.comp ⟨u.pt, u.continuous_pt⟩ := rfl

lemma baseChange_map (A : G.Slice Y) (a : SFT.Cart u Y' Y) :
    (A.baseChange a).map = a.hom ≫ A.map := rfl

lemma baseChange_p (A : G.Slice Y) (a : SFT.Cart u Y' Y) :
    (A.baseChange a).p = a.hom ≫ A.p :=
  Category.assoc ..

lemma baseChange_D (A : G.Slice Y) (a : SFT.Cart u Y' Y) (i) :
    (A.baseChange a).D i = (A.D i).comap a.hom := by
  rw [D, D, baseChange_p, Scheme.IdealSheafData.comap_comp]

lemma IsCube.baseChange
    {K : Cube (Fin F.n) ⥤ SFT T} {K' : Cube (Fin F.n) ⥤ SFT T'}
    {A : G.Slice (K.obj Cube.empty)} (h : A.IsCube K) (a : SFT.CartNat u K' K) :
    (A.baseChange (a.app Cube.empty)).IsCube K' where
  cartesian ab ac bd cd ha hd :=
    SFT.Cart.isPullback (h.cartesian ab ac bd cd ha hd)
      (a.comm ab) (a.comm ac) (a.comm bd) (a.comm cd)
  closed f := MorphismProperty.of_isPullback (a.comm f).pb (h.closed f)
  range i := by
    rw [baseChange_D, Scheme.IdealSheafData.support_comap]
    change Set.range _ = (a.app Cube.empty).hom ⁻¹' (A.D i).support
    rw [← h.range]
    simpa using Scheme.image_preimage_eq_of_isPullback
      (a.comm (Cube.stop (.one i))).pb Set.univ

@[ext] lemma ext {A B : G.Slice Y} (hg : A.g = B.g) (hm : A.map = B.map) : A = B := by
  cases A; cases B; cases hg; cases hm; rfl

lemma baseChange_comp {T'' : Scheme.{0}} {v : T'' ⟶ T'} {Y'' : SFT T''}
    (A : G.Slice Y) (a : SFT.Cart u Y' Y) (b : SFT.Cart v Y'' Y') :
    A.baseChange (b.comp a) = (A.baseChange a).baseChange b := by
  apply ext
  · apply ContinuousMap.ext
    intro x
    exact congrArg A.g (Scheme.pt.pt_comp v u x)
  · exact Category.assoc ..

lemma baseChange_cast {u' : T' ⟶ T}
    (A : G.Slice Y) (a : SFT.Cart u Y' Y) (e : u = u') :
    A.baseChange (a.cast e) = A.baseChange a := by
  subst e
  rfl

lemma baseChange_id (A : G.Slice Y) :
    A.baseChange (SFT.Cart.id Y) = A := by
  apply ext
  · apply ContinuousMap.ext
    intro x
    exact congrArg A.g (Scheme.pt.pt_id x)
  · exact Category.id_comp _

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Slice
