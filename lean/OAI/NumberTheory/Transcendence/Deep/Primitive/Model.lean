module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArCenter
public import OAI.NumberTheory.Transcendence.Geo.Point.Density
public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Neighborhoods at a valuation

We use arithmetic pairs `P : ArPair ι` over `B → k`. At an h-point
`w : ArPt k` (a valuation ring W/k in an algebraically closed field Ω),
neighborhoods are pairs with a W-point of `P.X`. We show there is
a cofinal directed system of neighborhoods, the `Model`s, namely those with
`P.X` affine and the distinguished point schematically dense in both sides.

An auxiliary valuation V of Ω over B yields a canonical valuation-site
point, using V and the join of W and V; and thus yields a center on `P.Y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

variable {B k : Type} [CommRing B] [Field k] {ι : B →+* k} {w : ArPt k}

namespace ArPair

structure Model (ι : B →+* k) (w : ArPt k) where
  obj : ArPair ι
  x : w.on obj.X
  [affine : IsAffine obj.X.X]
  [dense : IsSchemeTheoreticallyDominant x.val.hom]
  [denseY : IsSchemeTheoreticallyDominant (x.val.hom ≫ obj.j)]

namespace Model

attribute [instance] affine dense denseY

variable {P : ArPair ι} {a b c : Model ι w}

lemma ext_pt {f g : a.obj ⟶ P} (e : f.left.pt a.x = g.left.pt a.x) : f = g := by
  have h : a.x.val.hom ≫ f.left.hom = a.x.val.hom ≫ g.left.hom :=
    congrArg (fun z => z.val.hom) e
  apply ArPair.ext
  · exact SFT.Hom.ext (IsSchemeTheoreticallyDominant.ext P.X.π (by simp) _ h)
  · apply SFT.Hom.ext
    apply IsSchemeTheoreticallyDominant.ext P.Y.π (by simp) (a.x.val.hom ≫ a.obj.j)
    rw [Category.assoc, Category.assoc, ← f.comm, ← g.comm,
      ← Category.assoc, h, Category.assoc]

instance : Preorder (Model ι w) where
  le a b := ∃ f : b.obj ⟶ a.obj, f.left.pt b.x = a.x
  le_refl _ := ⟨𝟙 _, SFT.pt_id _⟩
  le_trans _ _ _ h g := by
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := g
    exact ⟨g ≫ f, by rw [comp_left, SFT.pt_comp, hg, hf]⟩

def map (h : a ≤ b) : b.obj ⟶ a.obj := Classical.choose h

@[simp] lemma map_pt (h : a ≤ b) : (map h).left.pt b.x = a.x :=
  Classical.choose_spec h

lemma map_refl (a : Model ι w) : map (le_refl a) = 𝟙 a.obj :=
  ext_pt (by simp)

lemma map_trans (h : a ≤ b) (g : b ≤ c) : map (h.trans g) = map g ≫ map h :=
  ext_pt (by simp)

private lemma left_refine {X : SchFT k} (x : w.on X) :
    ∃ (Z : SchFT k) (f : Z ⟶ X) (z : w.on Z),
      f.pt z = x ∧ IsAffine Z.X ∧ IsSchemeTheoreticallyDominant z.val.hom := by
  obtain ⟨U, i, _, _, y, hy⟩ : ∃ (U : Scheme) (i : U ⟶ X.X)
      (_ : IsAffine U) (_ : IsOpenImmersion i), ∃ y : U.pt w.W, i.pt y = x.val := by
    obtain ⟨a, y, e⟩ := X.X.affineCover.exists_pt x.val
    exact ⟨_, _, inferInstance, inferInstance, y, e⟩
  let p := y.hom
  have ha : IsAffine p.image := isAffine_of_isAffineHom p.imageι
  let g := p.imageι ≫ i
  have e : p.toImage ≫ g = x.val.hom := by
    unfold g
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact congrArg Scheme.pt.hom hy
  have : IsSFT (g ≫ X.π) := {}
  exact ⟨⟨_, g ≫ X.π⟩, ⟨g, rfl⟩, ⟨⟨p.toImage⟩, Scheme.pt.ext <| by
    change p.toImage ≫ g ≫ X.π = _
    rw [← Category.assoc, e]
    exact congrArg Scheme.pt.hom x.prop⟩, Subtype.ext <| Scheme.pt.ext e,
    ha, (inferInstance : IsSchemeTheoreticallyDominant p.toImage)⟩

lemma refine_pt (P : ArPair ι) (x : w.on P.X) :
    ∃ (a : Model ι w) (f : a.obj ⟶ P), f.left.pt a.x = x := by
  obtain ⟨X, f, z, e, _, _⟩ := left_refine x
  let j := f.hom ≫ P.j
  let g := j.imageι
  have : IsSFT (g ≫ P.Y.π) := {}
  let Y : SchFT B := ⟨_, g ≫ P.Y.π⟩
  have : IsProper Y.π := inferInstanceAs (IsProper (g ≫ P.Y.π))
  let Q : ArPair ι :=
    ⟨X, Y, j.toImage, by
      change j.toImage ≫ j.imageι ≫ P.Y.π = _
      rw [← Category.assoc, Scheme.Hom.toImage_imageι]
      rw [show j = f.hom ≫ P.j from rfl, Category.assoc, P.comm, f.over_assoc]⟩
  have : IsAffine Q.X.X := inferInstanceAs (IsAffine X.X)
  have : IsSchemeTheoreticallyDominant (z.val.hom ≫ Q.j) :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (z.val.hom ≫ j.toImage))
  exact ⟨⟨Q, z⟩, ⟨f, ⟨g, rfl⟩, j.toImage_imageι.symm⟩, e⟩

instance : Nonempty (Model ι w) := by
  obtain ⟨a, -⟩ := refine_pt (base ι) (basePt w)
  exact ⟨a⟩

instance : IsDirectedOrder (Model ι w) where
  directed a b := by
    obtain ⟨P, g, h, x, hx, hx'⟩ := nhds_pair a.x b.x
    obtain ⟨c, f, e⟩ := refine_pt P x
    exact ⟨c, ⟨f ≫ g, by simp [e, hx]⟩, ⟨f ≫ h, by simp [e, hx']⟩⟩

lemma refine_over (a : Model ι w) (P : ArPair ι) (x : w.on P.X) :
    ∃ (b : Model ι w) (f : b.obj ⟶ P), a ≤ b ∧ f.left.pt b.x = x := by
  obtain ⟨c, f, e⟩ := refine_pt P x
  obtain ⟨b, h, h'⟩ := exists_ge_ge a c
  exact ⟨b, map h' ≫ f, h, by simp [e]⟩

end Model
end ArPair

namespace ArPt

abbrev genericEmb (w : ArPt k) : k →+* w.Ω := w.W.subtype.comp w.emb

variable {X X' : SchFT k}

def generic (x : w.on X) : X.X.pt w.Ω := x.val.map w.W.subtype

lemma pt_generic (f : X ⟶ X') (x : w.on X) :
    f.hom.pt (generic x) = generic (f.pt x) :=
  Scheme.pt.pt_map ..

lemma π_generic (x : w.on X) :
    X.π.pt (generic x) = Sp.pt w.genericEmb := by
  unfold generic
  rw [Scheme.pt.pt_map, x.prop, Sp.pt_map]

lemma subtype_dense (w : ArPt k) :
    IsSchemeTheoreticallyDominant (Sp.map w.W.subtype) :=
  dense_specMap _ Subtype.val_injective

abbrev baseMap (w : ArPt k) (ι : B →+* k) : B →+* w.Ω :=
  w.genericEmb.comp ι

/-- The relative Riemann--Zariski space. -/
abbrev Space (w : ArPt k) (ι : B →+* k) :=
  ↥(RZ.over (Set.range (w.baseMap ι)))

namespace Space

variable (v : w.Space ι)

abbrev V : ValuationSubring w.Ω := v.val.ring

def emb : B →+* v.V :=
  (w.baseMap ι).codRestrict _ (fun _ => v.prop (.intro _ rfl))

lemma subtype_comp_emb : v.V.subtype.comp v.emb = w.baseMap ι := rfl

abbrev join : ValuationSubring w.Ω := v.V ⊔ w.W

abbrev pair : ValPair where
  K := w.Ω
  small := v.V
  large := v.join
  le := le_sup_left

def inclW : w.W →+* v.join :=
  ValuationSubring.inclusion _ _ le_sup_right

lemma subtype_comp_inclW : v.join.subtype.comp v.inclW = w.W.subtype := rfl

lemma subtype_comp_incl : v.join.subtype.comp v.pair.incl = v.V.subtype := rfl

lemma incl_comp_emb :
    v.pair.incl.comp v.emb = v.inclW.comp (w.emb.comp ι) := rfl

def liftW (x : w.on X) : X.X.pt v.join :=
  x.val.map v.inclW

lemma pt_liftW (f : X ⟶ X') (x : w.on X) :
    f.hom.pt (v.liftW x) = v.liftW (f.pt x) :=
  Scheme.pt.pt_map ..

lemma liftW_generic (x : w.on X) :
    (v.liftW x).map v.join.subtype = generic x := by
  unfold liftW
  rw [Scheme.pt.map_map]
  rfl

lemma liftW_base (x : w.on X) :
    ((arSpace ι).obj X).hom.pt (v.liftW x) = (Sp.pt v.emb).map v.pair.incl := by
  unfold liftW
  rw [arSpace.hom, Scheme.pt.pt_map, Scheme.pt.pt_comp, x.prop, Sp.map_pt,
    Sp.toRingHom_pt, Sp.pt_map, Sp.pt_map, incl_comp_emb]

@[implicit_reducible]
def valPt (x : w.on X) : ValPoint ((arSpace ι).obj X) :=
  ⟨v.pair, Arrow.homMk _ _ (congrArg Scheme.pt.hom (v.liftW_base x))⟩

lemma valPt_idx (x : w.on X) : (v.valPt x).idx = v.pair := rfl

lemma valPt_large (x : w.on X) : (v.valPt x).largePt = v.liftW x := rfl

lemma valPt_small (x : w.on X) : (v.valPt x).smallPt = Sp.pt v.emb := rfl

lemma hom_comp (f : X ⟶ X') (x : w.on X) :
    (v.valPt x).hom ≫ (arSpace ι).map f = (v.valPt (f.pt x)).hom :=
  Arrow.hom_ext _ _ (congrArg Scheme.pt.hom (v.pt_liftW f x)) (Category.comp_id _)

lemma map_valPt (f : X ⟶ X') (x : w.on X) :
    valSites.map ((arSpace ι).map f) (v.valPt x) = v.valPt (f.pt x) :=
  congrArg (OverPoint.mk _) (v.hom_comp f x)

@[implicit_reducible]
def centerPt (P : ArPair ι) (x : w.on P.X) : P.Y.X.pt v.V :=
  P.hc.pt (v.valPt x)

lemma centerPt_incl (P : ArPair ι) (x : w.on P.X) :
    (v.centerPt P x).map v.pair.incl = P.j.pt (v.liftW x) :=
  P.hc.spec (v.valPt x)

lemma centerPt_generic (P : ArPair ι) (x : w.on P.X) :
    (v.centerPt P x).map v.V.subtype = P.j.pt (generic x) := by
  rw [← subtype_comp_incl, ← Scheme.pt.map_map, centerPt_incl,
    ← Scheme.pt.pt_map, liftW_generic]

lemma centerPt_base (P : ArPair ι) (x : w.on P.X) :
    P.Y.π.pt (v.centerPt P x) = Sp.pt v.emb := by
  apply RegularCenter.map_injective _ v.pair.incl_injective
  dsimp only
  rw [← Scheme.pt.pt_map, centerPt_incl, ← Scheme.pt.pt_comp, P.comm]
  exact v.liftW_base x

lemma eq_centerPt (P : ArPair ι) (x : w.on P.X) (y : P.Y.X.pt v.V)
    (hy : y.map v.V.subtype = P.j.pt (generic x)) :
    y = v.centerPt P x := by
  have := (P.hc).sep
  exact RegularCenter.map_injective v.V.subtype Subtype.val_injective
    (hy.trans (v.centerPt_generic P x).symm)

lemma pt_centerPt {P Q : ArPair ι} (f : P ⟶ Q) (x : w.on P.X) :
    f.right.hom.pt (v.centerPt P x) = v.centerPt Q (f.left.pt x) := by
  apply v.eq_centerPt
  rw [← Scheme.pt.pt_map, centerPt_generic, ← Scheme.pt.pt_comp, ← f.comm,
    Scheme.pt.pt_comp, pt_generic]

end Space
end ArPt

namespace ArPair.Model

variable (a : Model ι w) (v : w.Space ι)

def genericX : a.obj.X.X.pt w.Ω := ArPt.generic a.x

def genericY : a.obj.Y.X.pt w.Ω := a.obj.j.pt a.genericX

instance : IsSchemeTheoreticallyDominant a.genericX.hom :=
  have := w.subtype_dense
  inferInstanceAs (IsSchemeTheoreticallyDominant (Sp.map w.W.subtype ≫ a.x.val.hom))

instance : IsSchemeTheoreticallyDominant a.genericY.hom := by
  have := w.subtype_dense
  change IsSchemeTheoreticallyDominant ((Sp.map w.W.subtype ≫ a.x.val.hom) ≫ a.obj.j)
  rw [Category.assoc]
  infer_instance

lemma base_genericX : a.obj.X.π.pt a.genericX = Sp.pt w.genericEmb := ArPt.π_generic _

lemma base_genericY : a.obj.Y.π.pt a.genericY = Sp.pt (w.baseMap ι) := by
  unfold genericY
  rw [← Scheme.pt.pt_comp, a.obj.comm, Scheme.pt.pt_comp, base_genericX, Sp.map_pt, Sp.toRingHom_pt]

end ArPair.Model

namespace ArPair

abbrev vSites (ι : B →+* k) := valSites.pre (left ι ⋙ arSpace ι)
abbrev ySites (ι : B →+* k) := zarSites.pre (right ι ⋙ SFT.forget _)

namespace Model

variable (a : Model ι w) (v : w.Space ι)

abbrev point : ((vSites ι).obj a.obj).pt := v.valPt a.x
abbrev leftPt : a.obj.X.X.pt v.join := v.liftW a.x
abbrev rightPt : a.obj.Y.X.pt v.V := v.centerPt a.obj a.x

abbrev center : a.obj.Y.X := (a.rightPt v).support

lemma point_left : ValPoint.largePt (a.point v) = a.leftPt v := rfl

lemma leftPt_generic : (a.leftPt v).map v.join.subtype = a.genericX := v.liftW_generic _
lemma rightPt_generic : (a.rightPt v).map v.V.subtype = a.genericY := v.centerPt_generic ..

lemma rightPt_incl : (a.rightPt v).map v.pair.incl = a.obj.j.pt (a.leftPt v) :=
  v.centerPt_incl ..

lemma rightPt_base : a.obj.Y.π.pt (a.rightPt v) = Sp.pt v.emb := v.centerPt_base ..

lemma point_center :
    (centers ι).zar.app a.obj (a.point v) = a.center v := rfl

variable {a} {b : Model ι w}

lemma map_genericX (h : a ≤ b) :
    (map h).left.hom.pt b.genericX = a.genericX := by
  rw [genericX, ArPt.pt_generic, map_pt]
  rfl

lemma map_genericY (h : a ≤ b) :
    (map h).right.hom.pt b.genericY = a.genericY := by
  unfold genericY
  rw [← Scheme.pt.pt_comp, ← (map h).comm, Scheme.pt.pt_comp, map_genericX]

lemma map_point (h : a ≤ b) :
    (vSites ι).map (map h) (b.point v) = a.point v :=
  (v.map_valPt (map h).left b.x).trans (congrArg _ (map_pt h))

lemma map_leftPt (h : a ≤ b) :
    (map h).left.hom.pt (b.leftPt v) = a.leftPt v :=
  (v.pt_liftW (map h).left b.x).trans (congrArg _ (map_pt h))

lemma map_rightPt (h : a ≤ b) :
    (map h).right.hom.pt (b.rightPt v) = a.rightPt v :=
  (v.pt_centerPt (map h) b.x).trans (congrArg _ (map_pt h))

lemma map_center (h : a ≤ b) :
    (map h).right.hom (b.center v) = a.center v := by
  unfold center
  rw [← Scheme.pt.support_pt, map_rightPt]

lemma map_y_center (h : a ≤ b) :
    (ySites ι).map (map h) (b.center v) = a.center v := map_center v h

end Model

end ArPair

end OAI.NumberTheory.Transcendence.Deep
