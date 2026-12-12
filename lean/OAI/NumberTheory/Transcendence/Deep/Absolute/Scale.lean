module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValRing

/-!
# Centers for valuation pairs

We work with either valuation in a pair, and the intermediate valuations
V[1/p] (if p is invertible in W).

Given a scheme pair X and a map j : X.left → Y, we seek a center on Y for
each test valuation over X: a lift of the W-point to V, or an intermediate
ring. This file proves existence, uniqueness and naturality results. Existence
will come from properness of the schemes Y (compactifications and models
in the application); the proper structure map need not be recorded for
the center API. Ringed geometric maps from ValSite X are then
provided using regularity.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep

inductive ValScale where
  | small
  | invert (n : ℕ)
  | large

namespace ValPair

variable (w : ValPair)

def inverted (n : ℕ) : ValuationSubring w.K where
  carrier := {x | x ∈ w.large ∧ ∃ m : ℕ, x * (n : w.K) ^ m ∈ w.small}
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  one_mem' := ⟨one_mem _, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨hx, m, hm⟩
    exact ⟨neg_mem hx, m, by rw [neg_mul]; exact neg_mem hm⟩
  add_mem' := by
    rintro x y ⟨hx, m, hm⟩ ⟨hy, k, hk⟩
    refine ⟨add_mem hx hy, m + k, ?_⟩
    rw [add_mul]
    apply add_mem
    · rw [pow_add, ← mul_assoc]
      exact mul_mem hm (pow_mem (natCast_mem _ _) _)
    · rw [add_comm, pow_add, ← mul_assoc]
      exact mul_mem hk (pow_mem (natCast_mem _ _) _)
  mul_mem' := by
    rintro x y ⟨hx, m, hm⟩ ⟨hy, k, hk⟩
    exact ⟨mul_mem hx hy, m + k, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem hm hk⟩
  mem_or_inv_mem' x := by
    refine (w.small.mem_or_inv_mem x).imp (fun h => ?_) (fun h => ?_)
    all_goals exact ⟨w.le h, 0, by simpa using h⟩

@[implicit_reducible]
def atScale : ValScale → ValuationSubring w.K
  | .small => w.small
  | .invert n => w.inverted n
  | .large => w.large

end ValPair

namespace ValScale

instance : Preorder ValScale where
  le s t := ∀ w : ValPair, w.atScale s ≤ w.atScale t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k w := (h w).trans (k w)

lemma small_le (s : ValScale) : small ≤ s := by
  intro w
  cases s with
  | small => exact le_rfl
  | invert _ => exact fun x hx => ⟨w.le hx, 0, by rw [pow_zero, mul_one]; exact hx⟩
  | large => exact w.le

lemma le_large (s : ValScale) : s ≤ large := by
  intro w
  cases s with
  | small => exact w.le
  | invert _ => exact fun _ hx => hx.1
  | large => exact le_rfl

end ValScale

variable {s t : ValScale}

namespace ValPair

variable (w : ValPair)

def inclScale (h : s ≤ t) : w.atScale s →+* w.atScale t :=
  ValuationSubring.inclusion _ _ (h w)

theorem inclScale_injective (h : s ≤ t) : Function.Injective (w.inclScale h) :=
  fun _ _ e => Subtype.ext (congrArg (Subtype.val (p := (· ∈ w.atScale t))) e)

def includeLarge (s : ValScale) : w.atScale s →+* w.large :=
  w.inclScale s.le_large

def includeSmall (s : ValScale) : w.small →+* w.atScale s :=
  w.inclScale s.small_le

theorem includeLarge_injective (s : ValScale) : Function.Injective (w.includeLarge s) :=
  w.inclScale_injective s.le_large

theorem includeLarge_comp (h : s ≤ t) :
    (w.includeLarge t).comp (w.inclScale h) = w.includeLarge s :=
  rfl

theorem range_invert (n : ℕ) (x : w.large) :
    x ∈ Set.range (w.includeLarge (.invert n)) ↔
      ∃ m : ℕ, x * (n : w.large) ^ m ∈ Set.range (w.includeLarge .small) := by
  have e (m : ℕ) : (↑(x * (n : w.large) ^ m) : w.K) = ↑x * (n : w.K) ^ m :=
    by change w.large.subtype (x * (n : w.large) ^ m) = _; rw [map_mul, map_pow, map_natCast]; rfl
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := y.property.2
    refine ⟨m, ⟨_, hm⟩, Subtype.ext ?_⟩
    rw [e, ← hy]
    rfl
  · rintro ⟨m, y, hy⟩
    refine ⟨⟨x, x.property, m, ?_⟩, rfl⟩
    rw [← e, ← hy]
    exact y.property

theorem unit_invert (n : ℕ) (h : IsUnit (n : w.large)) :
    IsUnit (n : w.atScale (.invert n)) := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨z, rfl⟩ := (w.range_invert n y).mpr
    ⟨1, 1, by rw [map_one, pow_one, mul_comm, hy]⟩
  exact IsUnit.of_mul_eq_one z (w.includeLarge_injective _ (by
    rw [map_mul, map_natCast, map_one, hy]))

theorem clear_invert (n : ℕ) (x : w.atScale (.invert n)) :
    ∃ (m : ℕ) (y : w.small), x * (n : w.atScale (.invert n)) ^ m = w.includeSmall _ y := by
  obtain ⟨m, y, h⟩ := (w.range_invert n _).mp ⟨x, rfl⟩
  exact ⟨m, y, w.includeLarge_injective _ (by rw [map_mul, map_pow, map_natCast, ← h]; rfl)⟩

theorem localization_invert (n : ℕ) (h : IsUnit (n : w.large)) :
    letI := (w.includeSmall (.invert n)).toAlgebra
    IsLocalization.Away (n : w.small) (w.atScale (.invert n)) := by
  let := (w.includeSmall (.invert n)).toAlgebra
  apply IsLocalization.Away.mk
  · rw [map_natCast]
    exact w.unit_invert n h
  · intro x
    rw [map_natCast]
    exact w.clear_invert n x
  · intro a b he
    obtain rfl := w.inclScale_injective (ValScale.small_le (.invert n)) he
    exact ⟨0, rfl⟩

end ValPair

variable {X X' : PairScheme} {Y Y' Z : Scheme.{0}}

namespace ValPoint

def largePt (p : ValPoint X) : X.left.pt p.idx.large :=
  ⟨p.hom.left⟩

def smallPt (p : ValPoint X) : X.right.pt p.idx.small :=
  ⟨p.hom.right⟩

lemma compat_pt (p : ValPoint X) :
    X.hom.pt p.largePt = p.smallPt.map (p.idx.includeLarge .small) :=
  Scheme.pt.ext (Arrow.w _)

lemma largePt_push (p : ValPoint X) (f : X ⟶ X') :
    largePt (p.push f) = f.left.pt p.largePt :=
  rfl

lemma smallPt_push (p : ValPoint X) (f : X ⟶ X') :
    smallPt (p.push f) = f.right.pt p.smallPt :=
  rfl

end ValPoint

/-- Centers exist, are unique, and regular. The latter two properties are
deduced from the sep and lft hypotheses. -/
structure HasCenter (X : PairScheme) (s : ValScale) (j : X.left ⟶ Y) : Prop where
  sep : Y.IsSeparated
  lft : ∃ (A : Type) (_ : CommRing A) (f : Y ⟶ Sp A), LocallyOfFiniteType f
  lifts (p : ValPoint X) : ∃ y : Y.pt (p.idx.atScale s),
    y.map (p.idx.includeLarge s) = j.pt p.largePt

namespace HasCenter

variable {j : X.left ⟶ Y} {j' : X'.left ⟶ Y'}

def pt (h : HasCenter X s j) (p : ValPoint X) : Y.pt (p.idx.atScale s) :=
  (h.lifts p).choose

lemma spec (h : HasCenter X s j) (p : ValPoint X) :
    (h.pt p).map (p.idx.includeLarge s) = j.pt p.largePt :=
  (h.lifts p).choose_spec

lemma eq_pt (h : HasCenter X s j) (p : ValPoint X)
    (y : Y.pt (p.idx.atScale s)) (hy : y.map (p.idx.includeLarge s) = j.pt p.largePt) :
    y = h.pt p :=
  let _ := h.sep
  RegularCenter.map_injective _ (p.idx.includeLarge_injective _) (hy.trans (h.spec p).symm)

lemma natural (h : HasCenter X s j) (h' : HasCenter X' s j')
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g = f.left ≫ j')
    (p : ValPoint X) :
    g.pt (h.pt p) = h'.pt (p.push f) := by
  refine h'.eq_pt (p.push f) _ ?_
  change (g.pt (h.pt p)).map (p.idx.includeLarge s) = _
  rw [← Scheme.pt.pt_map, h.spec, ← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp]
  rfl

lemma natural_post (h : HasCenter X s j) {j' : X.left ⟶ Y'} (h' : HasCenter X s j')
    (g : Y ⟶ Y') (w : j ≫ g = j')
    (p : ValPoint X) :
    g.pt (h.pt p) = h'.pt p := by
  apply h'.eq_pt
  rw [← Scheme.pt.pt_map, h.spec, ← Scheme.pt.pt_comp, w]

lemma changeScale (h : HasCenter X s j) (h' : HasCenter X t j) (hst : s ≤ t)
    (p : ValPoint X) :
    (h.pt p).map (p.idx.inclScale hst) = h'.pt p := by
  apply h'.eq_pt
  rw [Scheme.pt.map_map, ValPair.includeLarge_comp, h.spec]

lemma bigger (h : HasCenter X s j) (hst : s ≤ t) : HasCenter X t j where
  sep := h.sep
  lft := h.lft
  lifts p := ⟨(h.pt p).map (p.idx.inclScale hst), by
    rw [Scheme.pt.map_map, ValPair.includeLarge_comp, h.spec]⟩

lemma pull (h : HasCenter X s j) (f : X' ⟶ X) :
    HasCenter X' s (f.left ≫ j) where
  sep := h.sep
  lft := h.lft
  lifts p := ⟨h.pt (p.push f), by rw [Scheme.pt.pt_comp]; exact h.spec (p.push f)⟩

lemma liftProper (j : X.left ⟶ Y) (f : Y ⟶ Z) [IsProper f] (h : HasCenter X s (j ≫ f)) :
    HasCenter X s j where
  sep := by
    have := h.sep
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
    infer_instance
  lft := by
    obtain ⟨A, _, g, _⟩ := h.lft
    exact ⟨A, _, f ≫ g, by infer_instance⟩
  lifts p := by
    obtain ⟨z, hz, -⟩ := RegularCenter.lift_pt_of_proper' f (p.idx.includeLarge s)
      p.idx.large.subtype Subtype.val_injective rfl (h.pt p) (j.pt p.largePt)
        (by rw [h.spec, Scheme.pt.pt_comp])
    exact ⟨z, hz⟩

variable {A B : Type} [CommRing A] [CommRing B]

lemma smallSpec (u : X.right ⟶ Sp A) :
    HasCenter X .small (X.hom ≫ u) where
  sep := by infer_instance
  lft := ⟨A, _, 𝟙 _, by infer_instance⟩
  lifts p := ⟨u.pt p.smallPt, by
    rw [Scheme.pt.pt_comp, p.compat_pt, Scheme.pt.pt_map]⟩

lemma ofProper (j : X.left ⟶ Y) (f : Y ⟶ Sp A) [IsProper f] (u : X.right ⟶ Sp A)
    (w : j ≫ f = X.hom ≫ u) :
    HasCenter X .small j :=
  liftProper j f (w.symm ▸ smallSpec u)

/-- Test the model-center point on the base. -/
lemma base (h : HasCenter X s j) (f : Y ⟶ Sp A) (u : X.right ⟶ Sp A)
    (w : j ≫ f = X.hom ≫ u) (p : ValPoint X) :
    f.pt (h.pt p) = (u.pt p.smallPt).map (p.idx.includeSmall s) := by
  apply RegularCenter.map_injective _ (p.idx.includeLarge_injective _)
  dsimp only
  rw [← Scheme.pt.pt_map, h.spec, ← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp, p.compat_pt,
    Scheme.pt.pt_map, Scheme.pt.map_map]
  rfl

lemma base_small (h : HasCenter X .small j) (f : Y ⟶ Sp A) (u : X.right ⟶ Sp A)
    (w : j ≫ f = X.hom ≫ u) (p : ValPoint X) :
    f.pt (h.pt p) = u.pt p.smallPt :=
  (h.base f u w p).trans (Scheme.pt.map_id _)

/-- Intermediate valuation center over the generic fiber. It is enough that
B is generated by A after inverting n, hypotheses expressed without an
algebra instance. -/
lemma invertSpec (n : ℕ) (i : A →+* B)
    (hi : ∀ b : B, ∃ (m : ℕ) (a : A), b * (n : B) ^ m = i a)
    (u : X.right ⟶ Sp A) (v : X.left ⟶ Sp B) (w : v ≫ Sp.map i = X.hom ≫ u) :
    HasCenter X (.invert n) v where
  sep := by infer_instance
  lft := ⟨B, _, 𝟙 _, by infer_instance⟩
  lifts p := by
    let φ := (v.pt p.largePt).toRingHom
    have e : φ.comp i =
        (p.idx.includeLarge .small).comp (u.pt p.smallPt).toRingHom := by
      have := congrArg Scheme.pt.toRingHom
        (congrArg (fun f => Scheme.Hom.pt f p.largePt) w)
      rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
        p.compat_pt, Scheme.pt.pt_map, Sp.toRingHom_map] at this
      exact this
    have hm (b : B) : (φ b : p.idx.K) ∈ p.idx.atScale (.invert n) := by
      obtain ⟨m, a, h⟩ := hi b
      have hk : φ b ∈ Set.range (p.idx.includeLarge (.invert n)) := by
        refine (p.idx.range_invert n _).mpr ⟨m, (u.pt p.smallPt).toRingHom a, ?_⟩
        rw [← map_natCast φ, ← map_pow, ← map_mul, h]
        exact DFunLike.congr_fun e.symm a
      obtain ⟨x, hx⟩ := hk
      rw [← hx]
      exact x.property
    refine ⟨Sp.pt ((p.idx.large.subtype.comp φ).codRestrict (p.idx.atScale (.invert n)) hm), ?_⟩
    apply Sp.ptEquiv.injective
    change Scheme.pt.toRingHom _ = _
    rw [Sp.toRingHom_map, Sp.toRingHom_pt]
    exact RingHom.ext fun _ => Subtype.ext rfl

end HasCenter

/-! ## The ring sheaf at each scale -/

namespace ValSite

private lemma good_pow_natCast {S : Site} (R : RingSh S) (U : S.Obj) (n m : ℕ) :
    R.Good (U := U) ((n : R.Fam U) ^ m) :=
  (R.sheets.good_natCast U n).pow m

def invertSheets (X : PairScheme) (n : ℕ) :
    Sheets (fun p : (ValSite X).pt => ↥(p.idx.atScale (.invert n))) where
  Good a := (large X).Good (fun p x => p.idx.includeLarge _ (a p x))
  res := fun i _ ha => ha.res i
  locality h := (large X).sheets.locality h
  local_eq {_ _ _} ha hb {p} x h := by
    obtain ⟨_, _, _, h₁, h₂⟩ := (large X).sheets.local_eq ha hb x (congrArg _ h)
    exact ⟨_, _, _, h₁, fun q y => q.idx.includeLarge_injective _ (h₂ q y)⟩
  exists_good {p} r := by
    let S := ValSite X
    obtain ⟨U, x, a, ha, hx⟩ := (large X).sheets.exists_good (p := p) (p.idx.includeLarge _ r)
    obtain ⟨m, b₀, hb₀⟩ := (p.idx.range_invert n _).mp ⟨r, hx.symm⟩
    obtain ⟨V, y, i, hi, b, hb, rfl⟩ := (small X).sheets.exists_good_over x b₀
    obtain ⟨W, z, j, hj, he⟩ := (large X).sheets.local_eq ((smallToLarge X).good hb)
      ((large X).good_mul (ha.res i) (good_pow_natCast (large X) V n m))
      y (by subst x; exact hb₀)
    have k (q) (w : S.ptOver W q) := (q.idx.range_invert n _).mpr ⟨m, _, he q w⟩
    choose c hc using k
    exact ⟨W, z, c, ((ha.res i).res j).congr (fun q w => (hc q w).symm), by
      subst y x; exact p.idx.includeLarge_injective _ ((hc p z).trans hx)⟩

def scaleSheets (X : PairScheme) :
    (s : ValScale) → Sheets (fun p : (ValSite X).pt => ↥(p.idx.atScale s))
  | .small => (small X).sheets
  | .invert n => invertSheets X n
  | .large => (large X).sheets

lemma scaleSheets_includeLarge (X : PairScheme) (s : ValScale) :
    (scaleSheets X s).Map (large X).sheets (fun p => p.idx.includeLarge s) := by
  cases s with
  | small => exact (smallToLarge X).good
  | invert n => exact fun _ _ h => h
  | large => exact fun _ _ h => h

@[implicit_reducible]
def atScale (X : PairScheme) (s : ValScale) : RingSh (ValSite X) where
  stalk p := p.idx.atScale s
  sheets := scaleSheets X s
  good_zero := (scaleSheets_includeLarge X s).reflect (fun p => p.idx.includeLarge_injective s)
    (large X).good_zero
  good_one := (scaleSheets_includeLarge X s).reflect (fun p => p.idx.includeLarge_injective s)
    (large X).good_one
  good_neg ha := (scaleSheets_includeLarge X s).reflect (fun p => p.idx.includeLarge_injective s)
    ((large X).good_neg (scaleSheets_includeLarge X s ha))
  good_add ha hb := (scaleSheets_includeLarge X s).reflect (fun p => p.idx.includeLarge_injective s)
    ((large X).good_add (scaleSheets_includeLarge X s ha) (scaleSheets_includeLarge X s hb))
  good_mul ha hb := (scaleSheets_includeLarge X s).reflect (fun p => p.idx.includeLarge_injective s)
    ((large X).good_mul (scaleSheets_includeLarge X s ha) (scaleSheets_includeLarge X s hb))

instance (s : ValScale) (p : ValPoint X) : IsLocalRing ((atScale X s) p) :=
  inferInstanceAs (IsLocalRing (p.idx.atScale s))

instance (s : ValScale) (p : ValPoint X) : IsDomain ((atScale X s) p) :=
  inferInstanceAs (IsDomain (p.idx.atScale s))

abbrev includeLarge (X : PairScheme) (s : ValScale) : (atScale X s).Hom (large X) where
  stalk p := p.idx.includeLarge s
  good := scaleSheets_includeLarge X s

abbrev inclScale (X : PairScheme) (h : s ≤ t) : (atScale X s).Hom (atScale X t) where
  stalk p := p.idx.inclScale h
  good _ _ ha := (includeLarge X t).good.reflect (fun p => p.idx.includeLarge_injective _)
    ((includeLarge X s).good ha)

abbrev includeSmall (X : PairScheme) (s : ValScale) : (small X).Hom (atScale X s) :=
  inclScale X s.small_le

lemma pull_atScale (s : ValScale) (f : X ⟶ X') :
    (map f).pullSheets (atScale X' s).sheets = (atScale X s).sheets :=
  Sheets.eq_of_le fun _ _ ha =>
    (includeLarge X s).good.reflect (fun p => p.idx.includeLarge_injective _) <|
      (pull_large f) ▸ (map f).pull_map (includeLarge X' s).good ha

abbrev scaleMap (s : ValScale) (f : X ⟶ X') :
    RingSh.Map (map f) (atScale X' s) (atScale X s) where
  stalk _ := RingHom.id _
  good _ _ h := (pull_atScale s f) ▸ h

end ValSite

namespace PairSide

variable (d : PairSide)

lemma support_nhds {p : ValPoint X} {t : Set (d.proj.obj X)}
    (ht : t ∈ nhds (d.pt p.hom).support) :
    ∃ (U : (ValSite X).Obj) (_ : (ValSite X).ptOver U p), ∀ x, (d.proj.map U.hom) x ∈ t := by
  obtain ⟨t', hsub, hopen, hx⟩ := mem_nhds_iff.mp ht
  let V : (d.proj.obj X).Opens := ⟨t', hopen⟩
  obtain ⟨y, hy⟩ := (Scheme.pt.mem_range_pt_iff V.ι (d.pt p.hom)).mpr
    (by rw [V.range_ι]; exact hx)
  obtain ⟨Y, z, i, g, hi, h, h', -⟩ := d.refine p.hom V.ι y hy
  refine ⟨OverChart.mk Y i hi, ⟨z, h⟩, fun a => hsub ?_⟩
  change d.proj.map i a ∈ (V : Set (d.proj.obj X))
  rw [← V.range_ι, ← h']
  exact ⟨g a, rfl⟩

lemma regularCenter (X : PairScheme) :
    RegularCenter (d.ringSh X) (fun p => d.pt p.hom) where
  tendsto p t ht := by
    obtain ⟨U, x, h⟩ := d.support_nhds ht
    exact ⟨U, x, fun q y => by
      change (d.pt q.hom).support ∈ t
      rw [← y.fac, d.pt_comp, Scheme.pt.support_pt]
      exact h _⟩
  wholeAt p s hs := by
    obtain ⟨U, x, h⟩ := d.support_nhds hs.eventually
    exact ⟨U, x, (d.ring_good ((d.proj.map U.hom).rawMap s)
      (fun a _ => Scheme.RegAt.map _ _ (h a))).congr fun q y => by
        beta_reduce; rw [← y.fac, d.pt_comp, Scheme.pt.eval_pt]⟩

end PairSide

namespace ValSite

lemma regularCenter_large (X : PairScheme) :
    RegularCenter (large X) ValPoint.largePt :=
  PairSide.left.regularCenter X

lemma regularCenter_small (X : PairScheme) :
    RegularCenter (small X) ValPoint.smallPt :=
  PairSide.right.regularCenter X

end ValSite

namespace HasCenter

open ValSite

variable {j : X.left ⟶ Y} {j' : X'.left ⟶ Y'}

theorem regular (h : HasCenter X s j) : RegularCenter (atScale X s) h.pt := by
  obtain ⟨A, _, f, _⟩ := h.lft
  have := h.sep
  apply RegularCenter.reflect f _ (includeLarge X s).good (fun p => p.idx.includeLarge_injective s)
  change RegularCenter (large X) (fun p => (h.pt p).map (p.idx.includeLarge s))
  simp_rw [h.spec]
  exact (regularCenter_large X).post j

abbrev geom (h : HasCenter X s j) : Geom (ValSite X) (TopSite Y) :=
  h.regular.geom

abbrev ringMap (h : HasCenter X s j) : RingSh.Map h.geom Y.𝒪 (atScale X s) :=
  h.regular.ringMap

lemma natural_geom (h : HasCenter X s j) (h' : HasCenter X' s j')
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g = f.left ≫ j') :
    (TopSite.map g.cts).comp h.geom = h'.geom.comp (map f) :=
  TopSite.geom_ext fun p => congrArg Scheme.pt.support (h.natural h' f g w p)

lemma natural_raw (h : HasCenter X s j) (h' : HasCenter X' s j')
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g = f.left ≫ j') (a : Y'.𝒪.Raw) :
    h.ringMap.rawMap (g.map𝒪.rawMap a) = (scaleMap s f).rawMap (h'.ringMap.rawMap a) := by
  funext p
  change (h.pt p).eval (g.rawMap a) = _
  rw [← Scheme.pt.eval_pt, h.natural h' f g w]
  rfl

lemma natural_ringMap (h : HasCenter X s j) (h' : HasCenter X' s j')
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g = f.left ≫ j') :
    (h.ringMap.comp g.map𝒪).castBase (h.natural_geom h' f g w) =
      (scaleMap s f).comp h'.ringMap :=
  RingSh.Map.ext_raw fun a => by
    rw [RingSh.Map.castBase_rawMap]
    exact h.natural_raw h' f g w a

lemma spec_support (h : HasCenter X s j) (p : ValPoint X) :
    j p.largePt.support ⤳ h.geom p := by
  rw [← Scheme.pt.support_pt, ← h.spec]
  exact (h.pt p).specializes_support_map _

lemma spec_raw (h : HasCenter X s j) (p : ValPoint X) (a : Y.Raw) (ha : Y.RegAt (h.geom p) a) :
    p.idx.includeLarge s (h.ringMap.rawMap a p) = p.largePt.eval (j.rawMap a) := by
  rw [← Scheme.pt.eval_pt, ← h.spec]
  exact ((h.pt p).eval_map_of_reg _ _ ha).symm

lemma changeScale_geom (h : HasCenter X s j) (h' : HasCenter X t j)
    (hst : s ≤ t) (p : ValPoint X) :
    h'.geom p ⤳ h.geom p := by
  change (h'.pt p).support ⤳ _
  rw [← h.changeScale h' hst]
  exact (h.pt p).specializes_support_map _

lemma changeScale_raw (h : HasCenter X s j) (h' : HasCenter X t j)
    (hst : s ≤ t) (p : ValPoint X) (a : Y.Raw) (ha : Y.RegAt (h.geom p) a) :
    p.idx.inclScale hst (h.ringMap.rawMap a p) = h'.ringMap.rawMap a p := by
  change _ = (h'.pt p).eval a
  rw [← h.changeScale h' hst]
  exact ((h.pt p).eval_map_of_reg _ _ ha).symm

end HasCenter

/-! ## Constants -/

variable {A B : Type} [CommRing A] [CommRing B]

namespace ValSite

open PairSide

lemma good_const {S : Site} {R : RingSh S} [∀ p, IsLocalRing (R p)]
    {c : ∀ p, (Sp A).pt (R p)} (h : RegularCenter R c) :
    (Sheets.const S A).Map R.sheets (fun p => (c p).toRingHom) := by
  refine Sheets.map_from_const fun a => Sheets.global_of_wholeAt fun p => ?_
  simpa only [Sp.eval_raw] using h.wholeAt p (Sp.raw a) (Sp.regAt_raw _ _)

abbrev smallConst (u : X.right ⟶ Sp A) :
    (RingSh.const _ A).Hom (small X) where
  stalk p := (u.pt (ValPoint.smallPt p)).toRingHom
  good := good_const ((regularCenter_small X).post u)

abbrev largeConst (v : X.left ⟶ Sp A) :
    (RingSh.const _ A).Hom (large X) where
  stalk p := (v.pt (ValPoint.largePt p)).toRingHom
  good := good_const ((regularCenter_large X).post v)

abbrev scaleConst (s : ValScale) {v : X.left ⟶ Sp A} (h : HasCenter X s v) :
    (RingSh.const _ A).Hom (atScale X s) where
  stalk p := (h.pt p).toRingHom
  good := good_const h.regular

lemma natural_smallConst (f : X ⟶ X') (u : X.right ⟶ Sp A) (u' : X'.right ⟶ Sp B)
    (i : B →+* A) (w : f.right ≫ u' = u ≫ Sp.map i) (p : ValPoint X) (b : B) :
    smallConst u' (p.push f) b = smallConst u p (i b) := by
  have := congrArg (fun g => ((Scheme.Hom.pt g) p.smallPt).toRingHom) w
  beta_reduce at this
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt] at this
  exact DFunLike.congr_fun this b

lemma natural_largeConst (f : X ⟶ X') (v : X.left ⟶ Sp A) (v' : X'.left ⟶ Sp B)
    (i : B →+* A) (w : f.left ≫ v' = v ≫ Sp.map i) (p : ValPoint X) (b : B) :
    largeConst v' (p.push f) b = largeConst v p (i b) := by
  have := congrArg (fun g => ((Scheme.Hom.pt g) p.largePt).toRingHom) w
  beta_reduce at this
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt] at this
  exact DFunLike.congr_fun this b

lemma incl_smallConst (u : X.right ⟶ Sp A) (p : ValPoint X) (a : A) :
    p.idx.incl (smallConst u p a) = largeConst (X.hom ≫ u) p a := by
  change _ = ((X.hom ≫ u).pt p.largePt).toRingHom a
  rw [Scheme.pt.pt_comp, p.compat_pt, Scheme.pt.pt_map, Sp.toRingHom_map]
  rfl

lemma natural_scaleConst (f : X ⟶ X') {v : X.left ⟶ Sp A} {v' : X'.left ⟶ Sp B}
    (h : HasCenter X s v) (h' : HasCenter X' s v')
    (i : B →+* A) (w : f.left ≫ v' = v ≫ Sp.map i) (p : ValPoint X) (b : B) :
    scaleConst s h' (p.push f) b = scaleConst s h p (i b) := by
  have := congrArg Scheme.pt.toRingHom (h.natural h' f _ w.symm p)
  rw [Sp.map_pt, Sp.toRingHom_pt] at this
  exact DFunLike.congr_fun this.symm b

lemma compare_scaleConst {v : X.left ⟶ Sp A} (h : HasCenter X s v) (p : ValPoint X) (a : A) :
    p.idx.includeLarge s (scaleConst s h p a) = largeConst v p a := by
  have := congrArg Scheme.pt.toRingHom (h.spec p)
  rw [Sp.toRingHom_map] at this
  exact DFunLike.congr_fun this a

lemma include_smallConst {v : X.left ⟶ Sp A} (h : HasCenter X s v)
    (u : X.right ⟶ Sp B) (i : B →+* A) (w : v ≫ Sp.map i = X.hom ≫ u)
    (p : ValPoint X) (b : B) :
    p.idx.includeSmall s (smallConst u p b) = scaleConst s h p (i b) := by
  have := congrArg Scheme.pt.toRingHom (h.base _ _ w p)
  rw [Sp.toRingHom_map, Sp.map_pt, Sp.toRingHom_pt] at this
  exact DFunLike.congr_fun this.symm b

end ValSite

namespace HasCenter

open ValSite

variable {j : X.left ⟶ Y}

lemma base_raw (h : HasCenter X s j) (f : Y ⟶ Sp A) (u : X.right ⟶ Sp A)
    (w : j ≫ f = X.hom ≫ u) (p : ValPoint X) (a : A) :
    h.ringMap.rawMap (f.spCoord a) p = p.idx.includeSmall s (smallConst u p a) := by
  change (h.pt p).eval (f.spCoord a) = _
  rw [Scheme.Hom.eval_spCoord, h.base f u w, Sp.toRingHom_map]
  rfl

lemma base_small_raw (h : HasCenter X .small j) (f : Y ⟶ Sp A) (u : X.right ⟶ Sp A)
    (w : j ≫ f = X.hom ≫ u) (p : ValPoint X) (a : A) :
    h.ringMap.rawMap (f.spCoord a) p = smallConst u p a :=
  h.base_raw f u w p a

lemma base_scale_raw (h : HasCenter X s j) (f : Y ⟶ Sp A) {v : X.left ⟶ Sp A}
    (h' : HasCenter X s v) (w : j ≫ f = v) (p : ValPoint X) (a : A) :
    h.ringMap.rawMap (f.spCoord a) p = scaleConst s h' p a := by
  change (h.pt p).eval (f.spCoord a) = _
  rw [Scheme.Hom.eval_spCoord, h.natural_post h' f w]

end HasCenter

end OAI.NumberTheory.Transcendence.Deep
