module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ModelSpace
public import OAI.NumberTheory.Transcendence.Deep.Primitive.CenteredTower
public import OAI.NumberTheory.Transcendence.Deep.Absolute.RegularPair
public import OAI.NumberTheory.Transcendence.Deep.RZ.Sheaf
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValCoherence

/-!
# Model site towers

Over W, two towers with tip RZ: Zariski and valuation.
Each is coherent, so can be used for continuity of cohomology.

For this, we reduce to the general `CenteredTower` criterion. The model
space results provide surjectivity and basis for spaces. The main
remaining task is approximation of a point over V on a valuation-site
chart T, which we take affine. We have the point valued in (V, V·W).
Compactify T into a pair P, then track: by `track_chart`, both centers
in P can be read from a later model b, via a pair map to P. And we can
ensure the following for a Zar-open U in that model around the center of V:

* For every site point of the model with center in U,
  both induced centers on P lie in the opens of T.

So T admits a section over the preimage of U. This gives the claim.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open AlgebraicGeometry CategoryTheory

variable {B k : Type} [CommRing B] [Field k] (ι : B →+* k) (w : ArPt k)

namespace ArPt

abbrev smallRZ : C(w.Space ι, RZ w.Ω) := RZ.incl _

abbrev largeRZ : C(w.Space ι, RZ w.Ω) :=
  ⟨fun v => ⟨v.join⟩, by
    have h := RZ.continuous_join.comp ((smallRZ ι w).continuous.prodMk
      (continuous_const (y := (⟨w.W⟩ : RZ w.Ω))))
    exact h⟩

abbrev pairSh : ValPairSh (TopSite (w.Space ι)) :=
  .of Space.pair (RZ.sheaf (w.smallRZ ι)).sheets (RZ.sheaf (w.largeRZ ι)).sheets
    (Sheets.map_of_regAt fun _ _ h => (RZ.regAt_iff (w.largeRZ ι)).mpr
      ((RZ.regAt_iff (w.smallRZ ι)).mp h))

variable {w} {X : SchFT k} (x : w.on X)

lemma regularValPt : RegularPair (w.pairSh ι) (fun v => (Space.valPt v x).hom) := by
  have h : RegularCenter (w.pairSh ι).large (fun v => Sp.pt (Space.inclW v)) :=
    RegularCenter.sp_iff.mpr fun a => by
      simp only [Sp.toRingHom_pt]
      exact RZ.global_const (w.largeRZ ι) a (fun v => (Space.inclW v a).prop)
  refine regularPair_iff.mpr ⟨h.post x.val.hom, ?_⟩
  change RegularCenter (w.pairSh ι).small (fun v => Sp.pt (Space.emb v))
  refine RegularCenter.sp_iff.mpr fun a => ?_
  simp only [Sp.toRingHom_pt]
  exact RZ.global_const (w.smallRZ ι) (w.baseMap ι a) (fun v => (Space.emb v a).prop)

abbrev geom : Geom (TopSite (w.Space ι)) (ValSite ((arSpace ι).obj X)) :=
  (regularValPt ι x).geom

lemma geom_pt (v : w.Space ι) : geom ι x v = v.valPt x := rfl

lemma geom_step {Y : SchFT k} (f : X ⟶ Y) :
    (ValSite.map ((arSpace ι).map f)).comp (geom ι x) = geom ι (f.pt x) :=
  RegularPair.geom_post_eq _ _ _ (fun v => Space.hom_comp v f x)

lemma geom_small :
    (geom ι x).pullSheets (PairSide.right.ringSh _).sheets =
      (RZ.sheaf (w.smallRZ ι)).sheets :=
  (regularValPt ι x).geom_sheets .right

end ArPt

namespace ArPair.Model

abbrev spaces : TopTower (Model ι w) where
  obj a := a.obj.Y.X
  tip := w.Space ι
  step h := (map h).right.hom.cts
  proj a := ⟨a.center, a.continuous_center⟩
  step_refl a := by rw [map_refl]; rfl
  step_trans h e := by rw [map_trans h e]; rfl
  step_proj h := ContinuousMap.ext (fun v => map_center v h)

lemma wellCentered : (spaces ι w).WellCentered where
  spectral := inferInstanceAs (SpectralSpace (w.Space ι))
  surj a := a.surjective_center
  basis a v := a.basis_center v

abbrev valCentered : (spaces ι w).Centered where
  obj a := (vSites ι).obj a.obj
  step h := (vSites ι).map (map h)
  proj a := ArPt.geom ι a.x
  step_refl a := by rw [map_refl, Sites.map_id]
  step_trans h e := by rw [map_trans h e, Sites.map_comp]
  step_proj {a b} h :=
    (ArPt.geom_step ι b.x (map h).left).trans (congrArg (ArPt.geom ι) (map_pt h))
  center a := (centers ι).zar.app a.obj
  center_step h x :=
    congrArg (fun f => Geom.pt f x) ((centers ι).zar.naturality (map h)).symm
  center_proj _ _ := rfl

abbrev vTower := (valCentered ι w).tower
abbrev yTower := (spaces ι w).siteTower

variable {ι w}

lemma center_proj (a : Model ι w) :
    ((centers ι).zar.app a.obj).comp ((vTower ι w).proj a) = (yTower ι w).proj a :=
  TopSite.geom_ext (fun _ => rfl)

/-! ### Approximation -/

variable {a b : Model ι w} (v : w.Space ι)

private abbrev L := PairSide.left
private abbrev R := PairSide.right

private abbrev cp (p : ValPoint b.space) : b.obj.Y.X.pt p.idx.small :=
  b.obj.hc.pt p

/-- Track both valuation centers, with prescribed opens. -/
private lemma track_open (P : ArPair ι) (p : P.X ⟶ a.obj.X) [IsProper p.hom]
    (u : P.X.X.pt v.join) (t : P.Y.X.pt v.V)
    (e : p.hom.pt u = a.leftPt v) (e' : P.j.pt u = t.map v.pair.incl)
    (X : P.X.X.Opens) (Y : P.Y.X.Opens) (hx : u.support ∈ X) (hy : t.support ∈ Y) :
    ∃ (c : Model ι w) (h : a ≤ c) (g : c.obj ⟶ P) (U : c.obj.Y.X.Opens),
      g.left ≫ p = (map h).left ∧
      g.left.hom.pt (c.leftPt v) = u ∧ g.right.hom.pt (c.rightPt v) = t ∧
      c.center v ∈ U ∧
      ∀ q : ValPoint c.space, (cp q).support ∈ U →
        (g.left.hom.pt q.largePt).support ∈ X ∧ (g.right.hom.pt (cp q)).support ∈ Y := by
  obtain ⟨b, h, f, hf, rfl, rfl⟩ := a.track_chart v P p u t e e'
  obtain ⟨c, k, U, hU, hm⟩ := b.shrink_left v (f.left.hom ⁻¹ᵁ X) hx
  let g := map k ≫ f
  rw [← map_leftPt v k, ← Scheme.pt.pt_comp]
  rw [← map_rightPt v k, ← Scheme.pt.pt_comp] at hy ⊢
  refine ⟨c, h.trans k, g, U ⊓ g.right.hom ⁻¹ᵁ Y, ?_, rfl, rfl, ⟨hU, hy⟩, fun q hq =>
    ⟨hm _ ((c.obj.hc.spec_support q).mem_open U.2 hq.1), hq.2⟩⟩
  unfold g
  rw [comp_left, Category.assoc, hf, map_trans h k]
  rfl

private def Spreads {T : PairScheme} (f : T ⟶ a.space) (x : v.pair.arrow ⟶ T) : Prop :=
  ∃ (b : Model ι w) (h : a ≤ b) (U : b.obj.Y.X.Opens) (hu : b.center v ∈ U)
    (s : ∀ q : ValPoint b.space, (cp q).support ∈ U → (q.idx.arrow ⟶ T)),
    s (b.point v) hu = x ∧
    (∀ q hq, s q hq ≫ f = q.hom ≫ (arSpace ι).map (map h).left) ∧
    ∀ (d : PairSide) (C : (ValSite b.space).Obj)
      (g : ∀ q : ValPoint b.space, q.Lift C.hom → (cp q).support ∈ U),
      (d.ringSh b.space).GoodPoints (U := C) (fun q z => d.pt (s q (g q z)))

variable {T : PairScheme}

private lemma spread_affine [IsAffine T.left] [IsAffine T.right]
    (f : T ⟶ a.space) (hf : pairLFP f)
    (x : v.pair.arrow ⟶ T) (hx : x ≫ f = (a.point v).hom) : Spreads v f x := by
  obtain ⟨P, i, j, p, _, _, _, hij, hi, hj⟩ := a.compactify_chart f hf
  obtain ⟨b, h, g, U, hg, ex, ey, hu, claims⟩ := track_open v P p
    (i.pt (L.pt x)) (j.pt (R.pt x))
    (by
      rw [← Scheme.pt.pt_comp, hi]
      exact congrArg L.pt hx)
    (by
      rw [← Scheme.pt.pt_comp, hij, Scheme.pt.pt_comp, ← Scheme.pt.pt_map]
      exact congrArg _ (v.pair.pt_incl x))
    i.opensRange j.opensRange ⟨_, rfl⟩ ⟨_, rfl⟩
  have lift (q : ValPoint b.space) (hq : (cp q).support ∈ U) :
      ∃ y : q.idx.arrow ⟶ T,
        i.pt (L.pt y) = g.left.hom.pt q.largePt ∧
        j.pt (R.pt y) = g.right.hom.pt (cp q) := by
    obtain ⟨l, el⟩ := (Scheme.pt.mem_range_pt_iff i _).mpr (claims q hq).1
    obtain ⟨r, er⟩ := (Scheme.pt.mem_range_pt_iff j _).mpr (claims q hq).2
    have : T.hom.pt l = r.map q.idx.incl := by
      apply j.pt_injective
      rw [Scheme.pt.pt_map, er, ← Scheme.pt.pt_map, ← Scheme.pt.pt_comp, ← hij,
        Scheme.pt.pt_comp, el, ← Scheme.pt.pt_comp, g.comm, Scheme.pt.pt_comp]
      exact congrArg _ (b.obj.hc.spec q).symm
    exact ⟨Arrow.homMk _ _ (congrArg Scheme.pt.hom this), el, er⟩
  choose s hl hr using lift
  refine ⟨b, h, U, hu, s, Arrow.hom_ext _ _
      (congrArg Scheme.pt.hom (i.pt_injective ((hl _ hu).trans ex)))
      (congrArg Scheme.pt.hom (j.pt_injective ((hr _ hu).trans ey))),
    fun q hq => ?_, ?_⟩
  · apply Arrow.hom_ext
    · have e : f.left.pt (L.pt (s q hq)) = (map h).left.hom.pt q.largePt := by
        rw [← hi, Scheme.pt.pt_comp, hl, ← Scheme.pt.pt_comp, ← hg]
        rfl
      exact congrArg Scheme.pt.hom e
    · have e : f.right.pt (R.pt (s q hq)) = Scheme.Hom.pt (𝟙 (Sp B)) q.smallPt := by
        rw [← hj, Scheme.pt.pt_comp, hr, ← Scheme.pt.pt_comp, g.right.over]
        exact b.obj.hc.base_small _ _ (b.obj.comm.trans (Category.comp_id _).symm) q
      exact congrArg Scheme.pt.hom e
  · intro d C z
    cases d
    · apply RingSh.GoodPoints.of_post i
      exact (((L.regularCenter _).post g.left.hom).goodPoints C).congr
        (fun q t => (hl q (z q t)).symm)
    · apply RingSh.GoodPoints.of_post j
      exact ((b.obj.hc.regular.post g.right.hom).goodPoints C).congr
        (fun q t => (hr q (z q t)).symm)

private lemma spread (f : T ⟶ a.space) (hf : pairLFP f)
    (x : v.pair.arrow ⟶ T) (hx : x ≫ f = (a.point v).hom) : Spreads v f x := by
  obtain ⟨V, i, z, ⟨_, _⟩, _, _, rfl⟩ := v.pair.affine_neighborhood x
  have hi := (pairLFP_iff i).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨b, h, U, hu, s, rfl, fac, good⟩ := spread_affine v (i ≫ f)
    (pairLFP.comp_mem _ _ hi hf) z ((Category.assoc ..).symm.trans hx)
  exact ⟨b, h, U, hu, fun q hq => s q hq ≫ i, rfl, fun q hq =>
    (Category.assoc ..).trans (fac q hq), fun d C t =>
      ((good d C t).post (d.proj.map i)).congr (fun _ _ => (d.pt_comp _ _).symm)⟩

private lemma over_good_map {X Y : PairScheme} (f : X ⟶ Y)
    {C : (ValSite Y).Obj} {U : (ValSite X).Obj}
    (s : (ValSite X).Fam (fun p => ((ValSite.map f) p).Lift C.hom) U) :
    ((ValSite.map f).over C).Good s ↔
      ∀ d : PairSide, (d.ringSh X).GoodPoints (fun p x => d.pt (s p x).hom) := by
  rw [ValSite.over_good_iff]
  unfold RingSh.GoodPoints RingSh.GoodEval
  simp only [Geom.pullRing, PairSide.pull_ring]
  exact Iff.rfl

private lemma total_eq {X : PairScheme} {C : (ValSite X).Obj} {p q : ValPoint X}
    (x : p.Lift C.hom) (y : q.Lift C.hom) (e : p = q) (h : HEq x.hom y.hom) :
    (⟨p, x⟩ : ((ValSite X).yon C).Total) = ⟨q, y⟩ := by
  subst q
  rw [OverPoint.Lift.ext (eq_of_heq h)]

variable (ι w)

theorem approximates : (valCentered ι w).Approximates := by
  intro a C v x
  obtain ⟨b, h, U, hu, s, e, fac, good⟩ := spread v C.hom C.prop x.hom x.fac
  refine ⟨b, h, U, .chart ⟨fun q y => ⟨s q y.down, fac q y.down⟩, ?_⟩, ⟨hu⟩, ?_⟩
  · intro D t _
    exact (over_good_map ((arSpace ι).map (map h).left) _).mpr
      (fun d => good d D (fun q z => (t q z).down))
  · exact total_eq _ _ (map_point v h) (heq_of_eq e)

theorem v_coherent : (vTower ι w).Coherent :=
  (valCentered ι w).coherent (wellCentered ι w) (approximates ι w)

theorem y_coherent : (yTower ι w).Coherent := (wellCentered ι w).coherent

end ArPair.Model
end OAI.NumberTheory.Transcendence.Deep
