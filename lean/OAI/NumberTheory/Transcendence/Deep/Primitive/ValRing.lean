module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GermMap
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValSide
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Defs

/-!
# Small and large valuation ring sheaves

On the valuation-pair site for X, we consider a pair of sheaves of rings
`small → large` with stalks the two valuation rings. They can be viewed as
the associated sheaves of the presheaves of regular functions on,
respectively, right- and left-hand schemes of each chart. Here we construct
these intrinsic rings on the site, their functoriality and operations.

They are used as coefficients in primitive comparison and in crystalline
period constructions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep

namespace PairSide

section Line

private abbrev line : Scheme := Sp (Polynomial ℤ)

private def lineBase : line ⟶ Sp ℤ := Sp.map (algebraMap ℤ _)

private lemma line_lfp : LocallyOfFinitePresentation lineBase :=
  (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

private lemma specZ_ext {T : Scheme} (a b : T ⟶ Sp ℤ) : a = b :=
  Scheme.Hom.ext_spCoord a b (Subsingleton.elim a.spCoord b.spCoord ▸ fun _ => rfl)

private lemma line_section {T : Scheme} (s : T.Raw) (hs : T.RegOn Set.univ s) :
    ∃ f : T ⟶ line, f.spCoord Polynomial.X = s := by
  let r : Polynomial ℤ →+* T.regOnSubring Set.univ :=
    Polynomial.eval₂RingHom (Int.castRingHom _) ⟨s, hs⟩
  obtain ⟨f, hf⟩ := Scheme.Hom.exists_spCoord ((T.regOnSubring Set.univ).subtype.comp r)
    (fun a => (r a).property)
  exact ⟨f, by rw [hf]; simp [r]⟩

private lemma line_pt {A : Type} [CommRing A] (a : A) :
    ∃ y : line.pt A, y.toRingHom Polynomial.X = a :=
  ⟨Sp.pt (Polynomial.eval₂RingHom (Int.castRingHom _) a), by simp⟩

private lemma line_ext {A : Type} [CommRing A] (x y : line.pt A)
    (h : x.toRingHom Polynomial.X = y.toRingHom Polynomial.X) : x = y :=
  Sp.ptEquiv.injective (Polynomial.ringHom_ext
    (fun a => DFunLike.congr_fun
      (Subsingleton.elim (x.toRingHom.comp Polynomial.C) (y.toRingHom.comp Polynomial.C)) a) h)

end Line

variable (d : PairSide) {X : PairScheme}
  {p : ValPoint X} {U : (ValSite X).Obj}

/-- Every value is represented on a pointed chart. -/
theorem exists_raw (a : d.ring p.idx) :
    ∃ (V : (ValSite X).Obj) (z : (ValSite X).ptOver V p)
      (s : (d.proj.obj V.left).Raw),
      (d.proj.obj V.left).RegOn Set.univ s ∧ (d.pt z.hom).eval s = a := by
  have := line_lfp
  obtain ⟨y, hy⟩ := line_pt a
  obtain ⟨U, ⟨x⟩⟩ := (ValSite X).inhabited p
  obtain ⟨f, _⟩ := line_section (T := d.proj.obj U.left) 0 (by simp)
  obtain ⟨V, z, i, g, _, _, e⟩ := d.factor x (f ≫ lineBase) lineBase y
    (Scheme.pt.ext (specZ_ext ..))
  exact ⟨V, z, g.spCoord Polynomial.X, fun _ _ => g.regAt_spCoord ..,
    by rw [Scheme.Hom.eval_spCoord, e, hy]⟩

/-- Equal values may be identified by refinement. -/
theorem refine_raw {s t : (d.proj.obj U.left).Raw}
    (hs : (d.proj.obj U.left).RegOn Set.univ s)
    (ht : (d.proj.obj U.left).RegOn Set.univ t)
    (x : (ValSite X).ptOver U p) (h : (d.pt x.hom).eval s = (d.pt x.hom).eval t) :
    ∃ (V : (ValSite X).Obj) (z : (ValSite X).ptOver V p) (i : V ⟶ U),
      (ValSite X).map i p z = x ∧
      (d.proj.map i.left).rawMap s = (d.proj.map i.left).rawMap t := by
  have := line_lfp
  obtain ⟨f, rfl⟩ := line_section s hs
  obtain ⟨g, rfl⟩ := line_section t ht
  rw [Scheme.Hom.eval_spCoord, Scheme.Hom.eval_spCoord] at h
  obtain ⟨V, z, i, h₁, h₂⟩ := d.refine_eq x f g lineBase (specZ_ext ..) (line_ext _ _ h)
  exact ⟨V, z, i, h₁, by rw [← Scheme.Hom.comp_spCoord, ← Scheme.Hom.comp_spCoord, h₂]⟩

def ringBasis (X : PairScheme) :
    Sheets.Basis (fun p : (ValSite X).pt => ↥(d.ring p.idx)) where
  Basic {U} s := ∃ t : (d.proj.obj U.left).Raw,
    (d.proj.obj U.left).RegOn Set.univ t ∧ s = fun _ x => (d.pt x.hom).eval t
  res := by
    rintro U V i _ ⟨s, hs, rfl⟩
    exact ⟨_, hs.map (d.proj.map i.left), by
      funext p x; beta_reduce; rw [pt_res, Scheme.pt.eval_pt]⟩
  exists_basic {p} a := by
    obtain ⟨V, z, t, ht, h⟩ := d.exists_raw (p := p) a
    exact ⟨V, z, _, ⟨t, ht, rfl⟩, h⟩
  local_eq := by
    rintro U _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ p x h
    obtain ⟨V, z, i, he, e⟩ := d.refine_raw hs ht x h
    exact ⟨V, z, i, he, fun q y => by
      beta_reduce; rw [pt_res, Scheme.pt.eval_pt, Scheme.pt.eval_pt, e]⟩

theorem ring_neg (X : PairScheme) :
    (d.ringBasis X).generate.Map (d.ringBasis X).generate (fun _ => (- ·)) := by
  apply Sheets.Basis.map
  rintro U _ ⟨s, hs, rfl⟩
  exact (d.ringBasis X).good ⟨-s, hs.neg, funext₂ fun _ _ => (map_neg _ _).symm⟩

theorem ring_add (X : PairScheme) :
    (d.ringBasis X).generate.Map₂ (d.ringBasis X).generate (d.ringBasis X).generate
      (fun _ => (· + ·)) := by
  apply Sheets.Basis.map₂
  rintro U _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  exact (d.ringBasis X).good ⟨_, hs.add ht, funext₂ fun _ _ => (map_add _ _ _).symm⟩

theorem ring_mul (X : PairScheme) :
    (d.ringBasis X).generate.Map₂ (d.ringBasis X).generate (d.ringBasis X).generate
      (fun _ => (· * ·)) := by
  apply Sheets.Basis.map₂
  rintro U _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  exact (d.ringBasis X).good ⟨_, hs.mul ht, funext₂ fun _ _ => (map_mul _ _ _).symm⟩

@[implicit_reducible] def ringSh (X : PairScheme) : RingSh (ValSite X) where
  stalk p := d.ring p.idx
  sheets := (d.ringBasis X).generate
  good_zero := (d.ringBasis X).good ⟨0, by simp, funext₂ fun _ _ => (map_zero _).symm⟩
  good_one := (d.ringBasis X).good ⟨1, by simp, funext₂ fun _ _ => (map_one _).symm⟩
  good_neg hs := d.ring_neg X hs
  good_add hs ht := d.ring_add X hs ht
  good_mul hs ht := d.ring_mul X hs ht

instance (p : (ValSite X).pt) : IsLocalRing (d.ringSh X p) :=
  (inferInstance : IsLocalRing (d.ring p.idx))

instance (p : (ValSite X).pt) : IsDomain (d.ringSh X p) :=
  (inferInstance : IsDomain (d.ring p.idx))

lemma ring_good (s : (d.proj.obj U.left).Raw) (hs : (d.proj.obj U.left).RegOn Set.univ s) :
    (d.ringSh X).Good (U := U) (fun _ x => (d.pt x.hom).eval s) :=
  (d.ringBasis X).good ⟨s, hs, rfl⟩

lemma pull_ring {Y : PairScheme} (f : X ⟶ Y) :
    (ValSite.map f).pullSheets (d.ringSh Y).sheets = (d.ringSh X).sheets := by
  apply Sheets.eq_of_le
  apply Geom.from_pull_generate (d.ringBasis Y)
  rintro V _ ⟨s, hs, rfl⟩
  apply OverSite.from_over
  intro U g w
  refine (d.ring_good (U := U) _ (hs.map (d.proj.map g))).congr ?_
  intro p x
  change _ = (d.pt (x.hom ≫ g)).eval s
  rw [pt_comp, Scheme.pt.eval_pt]

end PairSide

abbrev ValPair.incl (p : ValPair) : p.small →+* p.large :=
  @Subring.inclusion _ _ p.small.toSubring p.large.toSubring p.le

lemma ValPair.incl_injective (p : ValPair) : Function.Injective p.incl := by
  intro a b h
  exact Subtype.ext (congrArg (fun t : p.large => t.val) h)

open PairSide

lemma ValPair.pt_incl (p : ValPair) {X : PairScheme} (f : p.arrow ⟶ X) :
    X.hom.pt (left.pt f) = (right.pt f).map p.incl :=
  Scheme.pt.ext (Arrow.w f)

lemma ValPair.eval_incl (p : ValPair) {X : PairScheme} (f : p.arrow ⟶ X)
    (s : X.right.Raw) (hs : X.right.RegAt (right.pt f).support s) :
    (left.pt f).eval (X.hom.rawMap s) = p.incl ((right.pt f).eval s) := by
  rw [← Scheme.pt.eval_pt, p.pt_incl]
  exact (right.pt f).eval_map_of_reg _ _ hs

namespace ValSite

variable {X Y : PairScheme} {U : (ValSite X).Obj}

/-- The small valuation ring sheaf. -/
abbrev small (X : PairScheme) : RingSh (ValSite X) := right.ringSh X

lemma good_small (s : U.left.right.Raw) (hs : U.left.right.RegOn Set.univ s) :
    (small X).Good (U := U)
      (fun p x => (⟨x.hom.right⟩ : U.left.right.pt p.idx.small).eval s) :=
  right.ring_good s hs

lemma pull_small (f : X ⟶ Y) :
    (map f).pullSheets (small Y).sheets = (small X).sheets :=
  right.pull_ring f

lemma small_basis {s : (small X).Fam U} (hs : (small X).Good s)
    {p : ValPoint X} (x : (ValSite X).ptOver U p) :
    ∃ (V : (ValSite X).Obj) (y : (ValSite X).ptOver V p) (i : V ⟶ U)
      (t : V.left.right.Raw),
      (ValSite X).map i p y = x ∧ V.left.right.RegOn Set.univ t ∧
      ∀ q z, s q ((ValSite X).map i q z) = (right.pt z.hom).eval t := by
  obtain ⟨V, y, i, h, t, ht, e⟩ := hs p x
  exact ⟨V, y, i, t, h, ht, fun q z => congrFun (congrFun e q) z⟩

/-- The large valuation ring sheaf. -/
abbrev large (X : PairScheme) : RingSh (ValSite X) := left.ringSh X

lemma good_large (s : U.left.left.Raw) (hs : U.left.left.RegOn Set.univ s) :
    (large X).Good (U := U)
      (fun p x => (⟨x.hom.left⟩ : U.left.left.pt p.idx.large).eval s) :=
  left.ring_good s hs

lemma pull_large (f : X ⟶ Y) :
    (map f).pullSheets (large Y).sheets = (large X).sheets :=
  left.pull_ring f

lemma large_basis {s : (large X).Fam U} (hs : (large X).Good s)
    {p : ValPoint X} (x : (ValSite X).ptOver U p) :
    ∃ (V : (ValSite X).Obj) (y : (ValSite X).ptOver V p) (i : V ⟶ U)
      (t : V.left.left.Raw),
      (ValSite X).map i p y = x ∧ V.left.left.RegOn Set.univ t ∧
      ∀ q z, s q ((ValSite X).map i q z) = (left.pt z.hom).eval t := by
  obtain ⟨V, y, i, h, t, ht, e⟩ := hs p x
  exact ⟨V, y, i, t, h, ht, fun q z => congrFun (congrFun e q) z⟩

/-- Inclusion of the small valuation ring into the large one. -/
abbrev smallToLarge (X : PairScheme) : (small X).Hom (large X) where
  stalk p := p.idx.incl
  good := by
    apply (right.ringBasis X).map
    rintro U _ ⟨s, hs, rfl⟩
    exact (good_large (U := U) _ (hs.map U.left.hom)).congr
      (fun p x => p.idx.eval_incl x.hom s (hs _ trivial))

lemma smallToLarge_injective (p : ValPoint X) : Function.Injective (smallToLarge X p) :=
  p.idx.incl_injective

end ValSite

end OAI.NumberTheory.Transcendence.Deep
