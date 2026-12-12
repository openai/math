module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Scale
public import OAI.NumberTheory.Transcendence.Deep.Primitive.GoodPoints

/-!
# The valuation site represents valuation pairs

A classification of geometric maps into `ValSite X`: families of valuation
pairs mapping into X, with the rings of the pairs varying as sheaves,
and the pair of maps varying regularly.

`ValPairSh S` is the family of valuation pairs; `RegularPair R c` is
the regularity of the centers. We construct a geometric map
`RegularPair.geom` inducing the given point map and ring sheaves, and
prove uniqueness.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep
open PairSide

variable {S T : Site} {X Y : PairScheme}

/-- A family of valuation pairs with their small and large rings forming sheaves. -/
@[ext]
structure ValPairSh (S : Site) where
  idx : S.pt → ValPair
  sheets (d : PairSide) : Sheets (fun p => ↥(d.ring (idx p)))
  [add (d : PairSide) : (sheets d).Additive]
  [mul (d : PairSide) : (sheets d).HasMul]
  good_incl : (sheets right).Map (sheets left) (fun p => (idx p).incl)

namespace ValPairSh

attribute [instance] add mul

abbrev of (idx : S.pt → ValPair) (a : Sheets (fun p => ↥(idx p).small))
    (b : Sheets (fun p => ↥(idx p).large))
    [a.Additive] [a.HasMul] [b.Additive] [b.HasMul]
    (h : a.Map b (fun p => (idx p).incl)) : ValPairSh S where
  idx := idx
  sheets
    | left => b
    | right => a
  add d := by cases d <;> dsimp <;> infer_instance
  mul d := by cases d <;> dsimp <;> infer_instance
  good_incl := h

lemma ext_left {R R' : ValPairSh S} (e : ∀ p, R.idx p = R'.idx p)
    (h : HEq (R.sheets left) (R'.sheets left)) : R = R' := by
  rcases R with @⟨i, a, _, _, ha⟩
  rcases R' with @⟨j, b, _, _, hb⟩
  obtain rfl : i = j := funext e
  have hl : a left = b left := eq_of_heq h
  have hr : a right = b right := Sheets.eq_of_le <|
    fun _ _ hu => hb.reflect (fun p => (i p).incl_injective) (hl ▸ ha hu)
  obtain rfl : a = b := funext (by intro d; cases d <;> assumption)
  rfl

variable (R : ValPairSh S)

abbrev ring (d : PairSide) : RingSh S where
  stalk p := d.ring (R.idx p)
  sheets := R.sheets d
  good_zero := Sheets.good_zero _ _
  good_one := Sheets.good_one _ _
  good_neg hs := hs.neg
  good_add hs ht := hs.add ht
  good_mul hs ht := hs.mul ht

abbrev small : RingSh S := R.ring right
abbrev large : RingSh S := R.ring left

instance (d : PairSide) (p : S.pt) : IsLocalRing (R.ring d p) :=
  inferInstanceAs (IsLocalRing (d.ring (R.idx p)))

abbrev incl : R.small.Hom R.large where
  stalk p := (R.idx p).incl
  good := R.good_incl

abbrev pull (f : Geom T S) : ValPairSh T where
  idx p := R.idx (f p)
  sheets d := f.pullSheets (R.sheets d)
  add d := inferInstanceAs (f.pullRing (R.ring d)).sheets.Additive
  mul d := inferInstanceAs (f.pullRing (R.ring d)).sheets.HasMul
  good_incl := f.pull_map R.good_incl

@[simp] lemma pull_id : R.pull (Geom.id S) = R :=
  ext_left (fun _ => rfl) (heq_of_eq (Geom.pull_id _))

lemma pull_comp {U : Site} (f : Geom T S) (g : Geom U T) :
    R.pull (f.comp g) = (R.pull f).pull g :=
  ext_left (fun _ => rfl) (heq_of_eq (Geom.pull_comp ..))

end ValPairSh

abbrev ValSite.pairSh (X : PairScheme) : ValPairSh (ValSite X) where
  idx p := p.idx
  sheets d := (d.ringSh X).sheets
  good_incl := (ValSite.smallToLarge X).good

lemma ValSite.pull_pairSh (f : X ⟶ Y) :
    (ValSite.pairSh Y).pull (map f) = ValSite.pairSh X :=
  ValPairSh.ext_left (fun _ => rfl) (heq_of_eq (pull_large f))

/-- The map from a valuation-pair family varies regularly over S. -/
def RegularPair (R : ValPairSh S) (c : ∀ p, (R.idx p).arrow ⟶ X) : Prop :=
  ∀ d : PairSide, RegularCenter (R.ring d) (fun p => d.pt (c p))

lemma regularPair_iff {R : ValPairSh S} {c : ∀ p, (R.idx p).arrow ⟶ X} :
    RegularPair R c ↔ RegularCenter R.large (fun p => left.pt (c p)) ∧
      RegularCenter R.small (fun p => right.pt (c p)) :=
  ⟨fun h => ⟨h left, h right⟩, fun ⟨h, h'⟩ d => by cases d; exact h; exact h'⟩

lemma ValSite.regularPair (X : PairScheme) :
    RegularPair (ValSite.pairSh X) (fun p => p.hom) :=
  fun d => d.regularCenter X

namespace RegularPair

variable {R : ValPairSh S} {c : ∀ p, (R.idx p).arrow ⟶ X} (hc : RegularPair R c)

include hc in
lemma post (f : X ⟶ Y) : RegularPair R (fun p => c p ≫ f) := by
  intro d
  simp_rw [PairSide.pt_comp]
  exact (hc d).post _

include hc in
lemma pull (g : Geom T S) : RegularPair (R.pull g) (fun p => c (g p)) := by
  intro d
  refine RegularCenter.of_goodPoints fun U => .locality fun p u => ?_
  obtain ⟨V, ⟨v⟩⟩ := S.inhabited (g p)
  obtain ⟨W, w, j, e, t, ht, -⟩ := (g.over V).exists_good_over u v
  exact ⟨W, w, j, e, ((hc d).goodPoints V).pull ht⟩

abbrev L (c : ∀ p, (R.idx p).arrow ⟶ X) (f : Y ⟶ X) (p : S.pt) :=
  (⟨R.idx p, c p⟩ : ValPoint X).Lift f

abbrev Good {f : Y ⟶ X} {U : S.Obj} (s : S.Fam (L c f) U) : Prop :=
  ∀ d, (R.ring d).GoodPoints (fun p u => d.pt (s p u).hom)

private lemma fac {f : Y ⟶ X} {p : S.pt} (x : L c f p) (d : PairSide) :
    (d.proj.map f).pt (d.pt x.hom) = d.pt (c p) := by
  rw [← d.pt_comp, x.fac]

private lemma pair_ext {f : Y ⟶ X} {p : S.pt} {x y : L c f p}
    (hl : left.pt x.hom = left.pt y.hom) (hr : right.pt x.hom = right.pt y.hom) : x = y :=
  OverPoint.Lift.ext (Arrow.hom_ext _ _ (congrArg Scheme.pt.hom hl) (congrArg Scheme.pt.hom hr))

lemma local_eq {f : Y ⟶ X} (hf : pairLFP f) {U : S.Obj} {s t : S.Fam (L c f) U}
    (hs : Good s) (ht : Good t) {p : S.pt} (u : S.ptOver U p) (he : s p u = t p u) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (i : V ⟶ U), S.map i p v = u ∧
      ∀ q z, s q (S.map i q z) = t q (S.map i q z) := by
  have hl : LocallyOfFinitePresentation (left.proj.map f) := hf.1
  have hr : LocallyOfFinitePresentation (right.proj.map f) := hf.2
  obtain ⟨V, v, i, rfl, e⟩ := (hs left).local_eq (ht left) (left.proj.map f)
    (fun _ _ => by rw [fac, fac]) u (by rw [he])
  obtain ⟨W, w, j, rfl, e'⟩ := ((hs right).res i).local_eq ((ht right).res i) (right.proj.map f)
    (fun _ _ => by rw [fac, fac]) v (by rw [he])
  refine ⟨W, w, j ≫ i, S.map_comp .., fun q z => ?_⟩
  rw [S.map_comp]
  exact pair_ext (e q _) (e' q z)

open Scheme.pt in
include hc in
lemma exists_good {f : Y ⟶ X} (hf : pairLFP f) {p : S.pt} (x : L c f p) :
    ∃ (V : S.Obj) (v : S.ptOver V p) (s : S.Fam (L c f) V), Good s ∧ s p v = x := by
  obtain ⟨hl, hr⟩ := (pairLFP_iff f).mp hf
  obtain ⟨U, ⟨u⟩⟩ := S.inhabited p
  obtain ⟨V, v, i, -, a, ha, hax, hfa⟩ :=
    ((hc left).goodPoints U).lift f.left u _ (fac x left)
  obtain ⟨W, w, j, rfl, b, hb, hbx, hfb⟩ :=
    ((hc right).goodPoints V).lift f.right v _ (fac x right)
  obtain ⟨Z, z, k, rfl, e⟩ :=
    ((ha.res j).post Y.hom).local_eq (hb.map R.incl) f.right (fun q _ => by
      rw [← Scheme.pt.pt_comp, ← Arrow.w, Scheme.pt.pt_comp, hfa, pt_map, hfb]
      exact (R.idx q).pt_incl _) w (by rw [hax, hbx]; exact (R.idx p).pt_incl _)
  let s : S.Fam (L c f) Z := fun q t =>
    ⟨Arrow.homMk _ _ (congrArg hom (e q t)),
      Arrow.hom_ext _ _ (congrArg hom (hfa q _)) (congrArg hom (hfb q _))⟩
  refine ⟨Z, z, s, ?_, pair_ext hax hbx⟩
  intro d
  cases d
  · exact (ha.res j).res k
  · exact hb.res k

@[implicit_reducible]
def geom : Geom S (ValSite X) where
  pt p := ⟨R.idx p, c p⟩
  over U := show Sheets (L c U.hom) from
    { Good := Good
      res i _ hs d := (hs d).res i
      locality h d := .locality fun p u => by
        obtain ⟨_, _, _, e, h'⟩ := h p u
        exact ⟨_, _, _, e, h' d⟩
      exists_good := exists_good hc U.prop
      local_eq := local_eq U.prop }
  map i _ s hs d :=
    ((hs d).post (d.proj.map i.left)).congr fun _ _ => (d.pt_res _ i).symm

lemma geom_pt (p : S.pt) : hc.geom p = ⟨R.idx p, c p⟩ := rfl

lemma geom_over_good {V : (ValSite X).Obj} {U : S.Obj} (s : S.Fam (L c V.hom) U) :
    (hc.geom.over V).Good s ↔
      ∀ d, (R.ring d).GoodPoints (fun p u => d.pt (s p u).hom) :=
  Iff.rfl

lemma geom_sheets (d : PairSide) :
    hc.geom.pullSheets (d.ringSh X).sheets = R.sheets d := by
  apply Sheets.eq_of_le
  apply Geom.from_pull_generate (d.ringBasis X)
  rintro U s ⟨a, ha, rfl⟩ V t ht
  exact (((hc.geom_over_good t).mp ht) d).eval (fun _ _ => ha _ trivial)

lemma geom_pairSh :
    (ValSite.pairSh X).pull hc.geom = R :=
  ValPairSh.ext_left (fun _ => rfl) (heq_of_eq (hc.geom_sheets left))

lemma geom_pull (g : Geom T S) :
    hc.geom.comp g = (hc.pull g).geom := by
  refine Geom.ext (fun _ => rfl) fun U => g.from_pull ?_
  intro V s W t ht d
  exact (((hc.geom_over_good s).mp s.good) d).pull ht

lemma geom_congr {R' : ValPairSh S} {c' : ∀ p, (R'.idx p).arrow ⟶ X}
    (hc' : RegularPair R' c') (e : R = R')
    (h : ∀ p, hc.geom p = hc'.geom p) :
    hc.geom = hc'.geom := by
  subst R'
  obtain rfl : c = c' := funext (fun p => eq_of_heq (OverPoint.mk.inj (h p)).2)
  rfl

end RegularPair

lemma PairSide.goodPoints (d : PairSide) (U : (ValSite X).Obj) :
    (d.ringSh X).GoodPoints (U := U) (fun _ x => d.pt x.hom) := by
  intro p x
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ :=
    (d.proj.obj U.left).isBasis_affineOpens.mem_nhds_iff.mp
      (Filter.univ_mem (f := nhds (d.pt x.hom).support))
  rw [← hW.range_fromSpec] at hx
  let : IsOpenImmersion hW.fromSpec :=
    (show IsAffineOpen W from hW).isOpenImmersion_fromSpec
  let : LocallyOfFinitePresentation hW.fromSpec :=
    AlgebraicGeometry.locallyOfFinitePresentation_of_isOpenImmersion _
  obtain ⟨V, z, i, b, hi, he, -⟩ := d.factor x (𝟙 _) hW.fromSpec _
    ((Scheme.pt.pt_id _).trans ((d.pt x.hom).pt_lift _ hx).symm)
  rw [Category.comp_id] at he
  refine ⟨V, z, i, hi, _, _, hW.fromSpec, fun _ y => b.pt (d.pt y.hom),
    fun a => ?_, fun q y => ?_⟩
  · exact (d.ring_good (U := V) (b.spCoord a) (fun _ _ => b.regAt_spCoord ..)).congr
      (fun _ _ => b.eval_spCoord ..)
  · rw [← Scheme.pt.pt_comp, ← he]
    exact (d.pt_res y i).symm

namespace ValSite

lemma regularPair_geom (X : PairScheme) : Geom.id (ValSite X) = (regularPair X).geom :=
  Geom.ext (fun _ => rfl) fun U => Sheets.Good.map <|
    ((regularPair X).geom_over_good _).mpr (fun d => d.goodPoints U)

lemma eq_geom (f : Geom S (ValSite X)) :
    f = ((regularPair X).pull f).geom := by
  rw [← (regularPair X).geom_pull, ← regularPair_geom, Geom.id_comp]

lemma over_good_iff (f : Geom S (ValSite X)) {U : (ValSite X).Obj} {V : S.Obj}
    (s : S.Fam (fun p => (f p).Lift U.hom) V) :
    (f.over U).Good s ↔ ∀ d : PairSide,
      (f.pullRing (d.ringSh X)).GoodPoints (fun p t => d.pt (s p t).hom) := by
  have k (g : Geom S (ValSite X)) (e : f = g) : HEq (f.over U) (g.over U) := by cases e; rfl
  have h : f.over U = ((regularPair X).pull f).geom.over U := eq_of_heq (k _ (eq_geom f))
  rw [h]
  exact Iff.rfl

lemma geom_ext {f g : Geom S (ValSite X)} (e : ∀ p, f p = g p)
    (h : (pairSh X).pull f = (pairSh X).pull g) : f = g := by
  rw [eq_geom f, eq_geom g]
  exact RegularPair.geom_congr _ _ h e

end ValSite

namespace RegularPair

variable {R : ValPairSh S} {c : ∀ p, (R.idx p).arrow ⟶ X} (hc : RegularPair R c)

lemma geom_post (f : X ⟶ Y) : (ValSite.map f).comp hc.geom = (hc.post f).geom := by
  refine ValSite.geom_ext (fun _ => rfl) ?_
  rw [ValPairSh.pull_comp, ValSite.pull_pairSh, hc.geom_pairSh, (hc.post f).geom_pairSh]

lemma geom_post_eq {c' : ∀ p, (R.idx p).arrow ⟶ Y} (hc' : RegularPair R c')
    (f : X ⟶ Y) (e : ∀ p, c p ≫ f = c' p) :
    (ValSite.map f).comp hc.geom = hc'.geom := by
  obtain rfl : (fun p => c p ≫ f) = c' := funext e
  exact hc.geom_post f

lemma natural_geom {R' : ValPairSh T} {c' : ∀ p, (R'.idx p).arrow ⟶ Y}
    (hc' : RegularPair R' c') (f : X ⟶ Y) (g : Geom S T)
    (h : R'.pull g = R) (e : ∀ p, (hc.geom p).push f = hc'.geom (g p)) :
    (ValSite.map f).comp hc.geom = hc'.geom.comp g := by
  rw [hc.geom_post, hc'.geom_pull]
  exact geom_congr _ _ h.symm e

end RegularPair
end OAI.NumberTheory.Transcendence.Deep
