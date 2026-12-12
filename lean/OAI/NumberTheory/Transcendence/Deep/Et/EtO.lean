module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocFlat
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sections
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Schemes, charts and the structure sheaf on the étale site

* Morphisms from the strict localizations glue uniquely to a morphism
  of schemes provided they are étale locally represented by such.
* Charts on the small étale site are sheaves (subcanonicity).
* Ring sheaf `EtO X` with stalks the strict henselizations
  and sections identified with the usual global sections functor.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open OverPoint

variable {X Y Z : Scheme.{0}}

namespace EtSite

variable {U V W : X.EtChart} {ι : Type*}

lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)

/-- Cover criterion. -/
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩

set_option backward.isDefEq.respectTransparency false in
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), a ≫ f i = b ≫ f j →
      a.left ≫ g i = b.left ≫ g j) :
    ∃ l : U.left ⟶ Y, ∀ i, (f i).left ≫ l = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : p ≫ (f i).left = q ≫ (f j).left := pullback.condition
  have e : p ≫ g i = q ≫ g j := hg i j (.of (p ≫ (V i).hom)) ⟨p, rfl⟩
    ⟨q, show q ≫ (V j).hom = p ≫ (V i).hom by
      simpa using congrArg (· ≫ U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (pullback.lift a b h ≫ ·) e

lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.span ≫ a = t.span ≫ b) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]

lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.span ≫ g) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = t.span ≫ g := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = i.2.span ≫ l
  rw [← hu i, hg, span_res, Category.assoc, hl]

lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : g ≫ V.hom = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩

lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]

/-- Subcanonicity. -/
def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩

@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl

variable {D : Y.EtChart} {f : X ⟶ Y}

lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).over D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨i.left ≫ D.fst f, ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))

lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]

lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).over D).Global s ↔ ∃ g : X ⟶ D.left, g ≫ D.hom = f ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩

lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, g ≫ V.hom = 𝟙 X ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨U.hom ≫ g, by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)

end EtSite

namespace OverPoint.Lift

variable {x : X.GeomPt}

section
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

abbrev spanPt : Y.pt x.O := ⟨t.span⟩

lemma pt_spanPt : f.pt t.spanPt = x.locPoint := Scheme.pt.ext t.span_fac

lemma spanPt_val : t.spanPt.map x.val = t.up.pt := Scheme.pt.ext t.locPt_span

@[simp] lemma support_spanPt : t.spanPt.support = t.up.center := by
  change t.span (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg (· default) t.locPt_span

/-- Identification in the direction from strict henselization downstairs
to strict henselization upstairs. -/
def downO : x.O ≃+* t.up.O :=
  RingEquiv.ofBijective _ (bijective_pre t.down)

lemma spanPt_downO : t.spanPt.map t.downO.toRingHom = t.up.locPoint :=
  Scheme.pt.ext (show Sp.map (Sp.pre t.down) ≫ t.span = _ by
    rw [Sp.map_pre]; exact t.down_span)

/-- Germ of a section over a chart. -/
def germ : Γ(Y, ⊤) →+* x.O := t.spanPt.evalΓ

lemma germ_def (s : Γ(Y, ⊤)) : t.germ s = Sp.global.symm (t.span.appTop s) := rfl

lemma germ_val (s : Γ(Y, ⊤)) : x.val (t.germ s) = t.up.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_val]

@[simp] lemma germ_appTop (s : Γ(X, ⊤)) : t.germ (f.appTop s) = x.germ s := by
  rw [germ, ← Scheme.pt.evalΓ_pt, pt_spanPt, OverPoint.germ]

@[simp] lemma downO_germ (s : Γ(Y, ⊤)) : t.downO (t.germ s) = t.up.germ s := by
  rw [OverPoint.germ, ← t.spanPt_downO, Scheme.pt.evalΓ_map]
  rfl

lemma germ_isUnit (s : Γ(Y, ⊤)) : IsUnit (t.germ s) ↔ t.up.center ∈ Y.basicOpen s := by
  rw [← t.support_spanPt, Scheme.pt.support_basicOpen_iff_evalΓ, germ]

lemma germ_eq_iff (s r : Γ(Y, ⊤)) : t.germ s = t.germ r ↔
    Y.germOs ⊤ t.up.center trivial s = Y.germOs ⊤ t.up.center trivial r := by
  rw [← t.downO.injective.eq_iff, downO_germ, downO_germ, OverPoint.germ_eq_iff]

lemma germ_taut (y : Y.GeomPt) (s : Γ(Y, ⊤)) :
    y.mapO f ((y.taut f).germ s) = y.germ s :=
  (y.taut f).downO_germ s

lemma germ_ext (f : Y ⟶ X) [StrictUniqueLift f] {s r : Γ(Y, ⊤)}
    (h : ∀ (x : X.GeomPt) (t : x.Lift f), t.germ s = t.germ r) : s = r :=
  ext_germ (fun y => by rw [← germ_taut (f := f), h, germ_taut])

end

lemma germ_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) (s : Γ(V.left, ⊤)) :
    (t.res i).germ s = t.germ (i.left.appTop s) := by
  rw [germ_def, span_res]
  rfl

lemma spanPt_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) :
    (t.map w).spanPt.map (x.mapO f) = i.pt t.spanPt :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.span_map f w t)

lemma germ_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) (s : Γ(W, ⊤)) :
    x.mapO f ((t.map w).germ s) = t.germ (i.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_map, Scheme.pt.evalΓ_pt, germ]

lemma germ_basis (i : x.Idx) (a : x.basis.ring i) :
    (x.basis.pt i).germ (Sp.global a) = x.ofStage i a := by
  rw [germ_def, span_proj]
  change Sp.global.symm ((Sp.map (x.ofStage i)).appTop (Sp.global a)) = _
  rw [Sp.appTop_map_global, RingEquiv.symm_apply_apply]

lemma germ_eq_open {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
    {s r : Γ(Y, ⊤)} (h : t.germ s = t.germ r) :
    ∃ W : Y.Opens, t.up.center ∈ W ∧ W.ι.appTop s = W.ι.appTop r := by
  obtain ⟨W, hw, i, j, he⟩ := Y.presheaf.germ_eq t.up.center
    (U := ⊤) (V := ⊤) trivial trivial s r ((t.germ_eq_iff ..).mp h)
  change Y.Opens at W
  refine ⟨W, hw, ?_⟩
  rw [Scheme.Opens.ι_appTop]
  have hw' : W.ι ''ᵁ ⊤ = W := by simp
  -- change codomain
  have eq (A : Y.Opens) (e : A = W) :
      let g := Y.presheaf.map (homOfLE (show A ≤ ⊤ from le_top)).op
      g s = g r := by subst A; exact he
  exact eq _ hw'

set_option backward.isDefEq.respectTransparency.types false in
lemma refine_open {U : X.EtChart} (t : x.Lift U.hom)
    (W : U.left.Opens) (h : t.up.center ∈ W) :
    let V := Scheme.EtChart.of W.ι
    ∃ v : x.Lift (U.join V).hom, v.res (U.joinHom V) = t := by
  obtain ⟨u⟩ := (t.up.nonempty_lift_iff W.ι).mpr (by rw [W.range_ι]; exact h)
  exact ⟨⟨u.hom, (u.fac_assoc _).trans t.fac⟩, Lift.ext u.fac⟩

lemma exists_germ (a : x.O) :
    ∃ (U : X.EtChart) (t : x.Lift U.hom) (s : Γ(U.left, ⊤)), t.germ s = a := by
  obtain ⟨i, a, rfl⟩ := x.exists_ofStage a
  exact ⟨.of (x.basis.map i), x.basis.pt i, _, germ_basis i a⟩

end OverPoint.Lift

namespace EtO

private def classify (s : Γ(X, ⊤)) : X ⟶ Sp (Polynomial ℤ) :=
  Sp.adj.symm (Polynomial.eval₂RingHom (Int.castRingHom _) s)

private lemma classify_X (s : Γ(X, ⊤)) : Sp.adj (classify s) Polynomial.X = s := by
  rw [classify, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_X ..

private lemma classify_eq (s : Γ(X, ⊤)) (f : X ⟶ Sp (Polynomial ℤ))
    (h : s = Sp.adj f Polynomial.X) : classify s = f := by
  apply Sp.adj.injective
  exact Polynomial.ringHom_ext (DFunLike.congr_fun (show
    (Sp.adj (classify s)).comp Polynomial.C = (Sp.adj f).comp Polynomial.C
      from Subsingleton.elim ..)) ((classify_X s).trans h)

lemma glue_germ {U : X.EtChart} (s : ∀ x : X.GeomPt, x.Lift U.hom → x.O)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ r : Γ(V.left, ⊤), ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.germ r) :
    ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := by
  obtain ⟨g, hg⟩ := EtSite.glue_span (U := U) (fun x t => classify (Sp.global (s x t))) (by
    intro x t
    obtain ⟨V, u, f, e, r, hr⟩ := h x t
    refine ⟨V, u, f, e, classify r, fun y v => classify_eq _ _ ?_⟩
    rw [Sp.adj_comp, classify_X, hr, Lift.germ_def, RingEquiv.apply_symm_apply])
  refine ⟨Sp.adj g Polynomial.X, fun x t => ?_⟩
  rw [Lift.germ_def, ← Sp.adj_comp, ← hg, classify_X, RingEquiv.symm_apply_apply]

end EtO

set_option backward.isDefEq.respectTransparency false in
def EtOSheets (X : Scheme.{0}) : Sheets (fun x : (EtSite X).pt => x.O) where
  Good {U} s := ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r
  res i _ := by
    rintro ⟨r, hr⟩
    exact ⟨i.left.appTop r, fun x t => (hr _ _).trans (t.germ_res i r)⟩
  locality h := EtO.glue_germ _ h
  exists_good a := by
    obtain ⟨U, t, r, e⟩ := Lift.exists_germ a
    exact ⟨U, t, fun _ v => v.germ r, ⟨r, fun _ _ => rfl⟩, e⟩
  local_eq := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩ x t h
    rw [hr, hr'] at h
    obtain ⟨W, hw, he⟩ := t.germ_eq_open h
    obtain ⟨u, e⟩ := t.refine_open W hw
    let i := U.joinHom (Scheme.EtChart.of W.ι)
    refine ⟨_, u, i, e, fun y v => ?_⟩
    rw [hr, hr']
    exact (v.germ_res i r).trans ((congrArg v.germ he).trans (v.germ_res i r').symm)

/-- Structure ring on the small étale site, with stalks `x.O`. -/
abbrev EtO (X : Scheme.{0}) : RingSh (EtSite X) where
  stalk x := x.O
  sheets := EtOSheets X
  good_zero := ⟨0, fun _ t => (map_zero t.germ).symm⟩
  good_one := ⟨1, fun _ t => (map_one t.germ).symm⟩
  good_add := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r + r', fun x t => ?_⟩
    rw [map_add, ← hr, ← hr']; rfl
  good_neg := by
    rintro U s ⟨r, hr⟩
    refine ⟨-r, fun x t => ?_⟩
    rw [map_neg, ← hr]; rfl
  good_mul := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r * r', fun x t => ?_⟩
    rw [map_mul, ← hr, ← hr']; rfl

namespace EtO

instance : (EtOSheets X).Additive :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.Additive)) (EtO X)

instance : (EtOSheets X).HasMul :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.HasMul)) (EtO X)

@[reducible] instance (M : ModSh (EtO X)) (x : X.GeomPt) : Module x.O (M x) := M.instModule x

instance (M : ModSh (EtO X)) : (EtOSheets X).HasSMul M.sheets := ⟨fun _ _ _ => M.good_smul⟩

instance : (EtOSheets X).HasSMul (EtOSheets X) := ⟨fun _ _ _ => (EtO X).good_mul⟩

variable {U V : X.EtChart}

lemma good_iff (s : (EtO X).Fam U) :
    (EtO X).Good s ↔ ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := Iff.rfl

lemma germ_good (U : X.EtChart) (r : Γ(U.left, ⊤)) :
    (EtO X).Good (U := U) (fun _ t => t.germ r) := ⟨r, fun _ _ => rfl⟩

/-- Sections over a chart. -/
def secEquiv (U : X.EtChart) : Γ(U.left, ⊤) ≃+* (EtO X).Sec U where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkSec _ (germ_good U r))
    ⟨fun _ _ e => Lift.germ_ext U.hom fun x t => congrArg (fun s => s.app x t) e, fun s => by
      obtain ⟨r, hr⟩ := s.good
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun t => (hr x t).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_add t.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_mul t.germ _ _)

@[simp] lemma secEquiv_apply (U : X.EtChart) (r : Γ(U.left, ⊤))
    (x : X.GeomPt) (t : x.Lift U.hom) :
    secEquiv U r x t = t.germ r := rfl

lemma secEquiv_res (i : V ⟶ U) (r : Γ(U.left, ⊤)) :
    (EtO X).res i (secEquiv U r) = secEquiv V (i.left.appTop r) := by
  ext x t; exact t.germ_res i r

lemma global_germ (r : Γ(X, ⊤)) :
    (EtO X).sheets.Global (fun x => x.germ r) :=
  fun U => ⟨U.hom.appTop r, fun _ t => (t.germ_appTop r).symm⟩

lemma global_iff (s : (EtO X).Raw) :
    (EtO X).sheets.Global s ↔ ∃ r : Γ(X, ⊤), ∀ x, s x = x.germ r := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := hs (Scheme.EtChart.of (𝟙 X))
    let t (x : X.GeomPt) : x.Lift (𝟙 X) := ⟨x.hom, Category.comp_id _⟩
    exact ⟨r, fun x => (hr x (t x)).trans ((t x).germ_appTop r)⟩
  · rintro ⟨r, hr⟩
    exact (funext hr).symm ▸ global_germ r

def globalEquiv (X : Scheme.{0}) : Γ(X, ⊤) ≃+* (EtO X).Sections where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkGlobal _ (global_germ r))
    ⟨fun _ _ e => ext_germ fun x => congrArg (fun s => s.app x ()) e, fun s => by
      obtain ⟨r, hr⟩ := (global_iff _).mp s.isGlobal
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun _ => (hr x).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_add x.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_mul x.germ _ _)

@[simp] lemma globalEquiv_apply (r : Γ(X, ⊤)) (x : X.GeomPt) (u : Unit) :
    globalEquiv X r x u = x.germ r := rfl

/-- Functoriality of the étale structure sheaf. -/
abbrev map (f : X ⟶ Y) : RingSh.Map (EtSite.map f) (EtO Y) (EtO X) where
  stalk x := x.mapO f
  good := by
    apply OverSite.from_pull
    intro U V i w s
    obtain ⟨r, rfl⟩ := (secEquiv V).surjective s
    exact ⟨i.appTop r, fun x t => t.germ_map w r⟩

lemma map_stalk (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.mapO f := rfl

lemma rawMap_apply (f : X ⟶ Y) (s : (EtO Y).Raw) (x : X.GeomPt) :
    (map f).rawMap s x = x.mapO f (s (x.push f)) := rfl

@[simp] lemma rawMap_id (s : (EtO X).Raw) : (map (𝟙 X)).rawMap s = s :=
  funext fun x => DFunLike.congr_fun x.mapO_id (s x)

lemma rawMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : (EtO Z).Raw) :
    (map (f ≫ g)).rawMap s = (map f).rawMap ((map g).rawMap s) :=
  funext fun x => DFunLike.congr_fun (x.mapO_comp f g) (s (x.push (f ≫ g)))

lemma sections_globalEquiv (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (map f).sections (globalEquiv Y r) = globalEquiv X (f.appTop r) := by
  ext x
  exact x.germ_naturality f r

lemma sec_secEquiv {V : Y.EtChart} {f : X ⟶ Y} {i : U.left ⟶ V.left}
    (w : CommSq i U.hom V.hom f) (r : Γ(V.left, ⊤)) :
    (map f).sec (OverSite.square _ w) (secEquiv V r) = secEquiv U (i.appTop r) := by
  ext x t
  exact t.germ_map w r

end EtO

end OAI.NumberTheory.Transcendence
