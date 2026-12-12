module

public import OAI.NumberTheory.Transcendence.Drive.Operations
public import OAI.NumberTheory.Transcendence.Curves.Scheme.Paths
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPath
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
public import OAI.NumberTheory.Transcendence.Curves.PeriodSpec
public import OAI.NumberTheory.Transcendence.Exponential.Peak.One
public import OAI.NumberTheory.Transcendence.Exponential.Peak.PeriodSpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariantDeriv
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent
import OAI.NumberTheory.Transcendence.MixedTate.AV.BasePeriod
import OAI.NumberTheory.Transcendence.Curves.Scheme.LiftPath
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Realizing algebraic-group logarithms by affine-curve paths

We use local path generation by curves to reach a prescribed *small*
fraction of a logarithm. Then post-multiply to exactly reach the desired
logarithm (on a single curve). For data over a number field descend
to some finite extension.

On a curve mapped into an algebraic group, log increments are integrals
of regular differentials (via pullback of invariant differentials).
Consequently peak periods and one-motivic periods lie in the curve period
field.

Also in this file: base change of peak data.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Curves

namespace AGp

variable {k : Type} [Field k] {G : AGp (Sp k)}
variable {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

variable {σ : k →+* ℂ}

@[expose] public def affRun (G : AGp (Sp k)) (f : SFT.aff k A ⟶ G.alg) :
    C(Sol σ A, G.pt (Sp.pt σ)) :=
  ⟨fun x => G.run f x.affPt, (continuous_run f _).comp Sol.continuous_affPt⟩

variable [ExpTheory]

/-- Realize v as path increment, starting at zero. -/
@[expose] public def Reach (v : G.Lie (Sp.pt σ)) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : SmoothCurve k A)
    (f : SFT.aff k A ⟶ G.alg) (x y : Sol (.id k) A)
    (γ : Path (x.map σ : Sol σ A) (y.map σ)),
    PathConnectedSpace (Sol σ A) ∧ G.affRun f (x.map σ) = 0 ∧
      pathLog (γ.map (G.affRun f).continuous) = v

lemma Reach.map {H : AGp (Sp k)} {v : G.Lie (Sp.pt σ)} (h : Reach v) (u : G ⟶ H) :
    Reach (u.d _ v) := by
  obtain ⟨A, _, _, _, f, x, y, γ, hc, hx, rfl⟩ := h
  have w (z : Sol σ A) : H.affRun (f ≫ u.alg) z = u.pt _ (G.affRun f z) := by
    change H.run .. = _
    rw [run_comp, run_alg]; rfl
  refine ⟨A, _, _, inferInstance, f ≫ u.alg, x, y, γ, hc, by rw [w, hx, map_zero], ?_⟩
  rw [← pathLog_pt]
  exact pathLog_congr (fun _ => w _)

lemma Reach.of_viaCurve {y : G.ratPt}
    (p : Path (G.ratMap (Sp.pt σ) 0) (G.ratMap (Sp.pt σ) y))
    (h : ViaCurve σ (X := G.alg) (x := G.rawEquiv _ 0) (y := G.rawEquiv _ y) (.mk p)) :
    Reach (pathLog p) := by
  obtain ⟨A, _, _, _, f, x, z, γ, q, hc, -, -, -, hq, h⟩ := h
  change Path (G.ratMap (Sp.pt σ) 0) (G.ratMap (Sp.pt σ) y) at q
  change ∀ t, G.affRun f (γ t) = q t at h
  refine ⟨A, _, _, inferInstance, f, x, z, γ, hc, by simpa using h 0, ?_⟩
  rw [← homotopic_iff_log.mp (Path.Homotopic.Quotient.eq.mp hq : q.Homotopic p)]
  exact pathLog_congr h

open Exponential.Peak Filter Topology

public theorem reach_of_exp_rat [CurvePathGeneration]
    {G : AGp (Sp qbar)} [Smooth G.alg.π]
    (v : G.Lie (fiber qbar)) (y : G.ratPt) (hy : G.exp _ v = G.ratMap _ y) :
    Reach v := by
  let s := fiber qbar
  obtain ⟨U, hU, h⟩ :=
    CurvePathGeneration.local_viaCurve G.alg (G.rawEquiv s 0)
  change Set (G.pt s) at U
  have ha : Continuous (fun t : ℝ => G.exp s (t • v)) := by fun_prop
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ((ha.tendsto 0) (U := U) (by simpa using! hU))
  obtain ⟨n,hn,hlt⟩ := ((eventually_gt_atTop 0).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr))).exists
  have : NeZero n := ⟨hn.ne'⟩
  let w := (1 / (n : ℝ)) • v
  have hw : n • w = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
      mul_inv_cancel₀ (by positivity), one_smul]
  obtain ⟨z, hz⟩ := exists_map_of_division _ _ (G.exp s w) y (n := n) (by
    rw [← map_nsmul, hw, hy]
    rfl)
  change G.ratMap s z = _ at hz
  let p := straight (G.ratMap s 0) (G.ratMap s z) w (by simp [hz])
  have hv : Reach (pathLog p) := by
    apply Reach.of_viaCurve p (h _ _ p ?_)
    change Set.range p ⊆ U
    rintro _ ⟨t,rfl⟩
    rw [straight_apply, map_zero, zero_add, smul_smul]
    apply hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg t.property.1 (by positivity))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) t.property.2) hlt
  simpa [p, hw] using hv.map (n • 𝟙 G)

lemma reach_of_scheme {X : SchFT k} [IsAffine X.X] [Smooth X.π]
    (hd : ∀ z, X.π.rdim z = 1) [PathConnectedSpace (X.pt (Sp.pt σ))]
    (x y : X.ratPt) (γ : Path (X.ratMap (Sp.pt σ) x) (X.ratMap (Sp.pt σ) y))
    (f : X ⟶ G.alg) (hx : G.run f (X.ratMap (Sp.pt σ) x) = 0) :
    Reach (pathLog (γ.map (continuous_run f _))) := by
  obtain ⟨A, _, _, _, ⟨e⟩⟩ := exists_aff_curve X hd
  obtain ⟨a,ha⟩ := Sol.affPt_bijective.surjective (e.hom.pt x)
  obtain ⟨b,hb⟩ := Sol.affPt_bijective.surjective (e.hom.pt y)
  let c := (Sol.affPtHomeo σ A).symm
  have w (z : X.pt (Sp.pt σ)) :
      G.affRun (e.inv ≫ f) (c (e.hom.pt z)) = G.run f z := by
    change G.run _ _ = _
    rw [run_comp, Sol.affPt_affPtHomeo_symm, SFT.hom_inv_pt]
  refine ⟨A, _, _, inferInstance, e.inv ≫ f, a, b,
    (γ.map (c.continuous.comp (e.hom.continuous_pt _))).cast ?_ ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, SFT.pt_ratMap, ← ha, Sol.affPt_ratMap,
      Sol.affPtHomeo_symm_affPt]
  · rw [Function.comp_apply, SFT.pt_ratMap, ← hb, Sol.affPt_ratMap,
      Sol.affPtHomeo_symm_affPt]
  · exact (c.surjective.comp (fun z => ⟨e.inv.pt z, SFT.inv_hom_pt ..⟩)).pathConnectedSpace
      (c.continuous.comp (e.hom.continuous_pt _))
  · rw [← hx, ← w, SFT.pt_ratMap, ← ha, Sol.affPt_ratMap, Sol.affPtHomeo_symm_affPt]
  · exact pathLog_congr (fun _ => w _)

def reachesModel {S T U : Scheme.{0}} (w : U ⟶ T) {v : T ⟶ S} {u : U ⟶ S}
    {X : SFT S} {X₁ : SFT U} {X₂ : SFT T} (a : SFT.Cart u X₁ X) (b : SFT.Cart v X₂ X)
    {B : SFT U} (f : B ⟶ X₁) (x y : SFT.base _ ⟶ B) : Prop :=
  ∃ (Y : SFT T) (C : SFT.Cart w B Y)
    (g : Y ⟶ X₂) (p q : SFT.base _ ⟶ Y),
    Smooth Y.π ∧ IsAffineHom Y.π ∧
    f.hom ≫ a.hom = C.hom ≫ g.hom ≫ b.hom ∧
    x.hom ≫ C.hom = w ≫ p.hom ∧
    y.hom ≫ C.hom = w ≫ q.hom

section Descent

variable {L : IntermediateField ℚ ℂ} [NumberField L]
  {G₁ : AGp (Sp qbar)} {G₂ : AGp (Sp L)} {u₁ : Sp qbar ⟶ Sp k} {u₂ : Sp L ⟶ Sp k}
  {B : Type} [CommRing B] [Algebra qbar B] [SmoothCurve qbar B]

lemma reach_descend {s : (Sp k).pt ℂ}
    (a : Cart u₁ G₁ G) (e : u₁.pt (fiber qbar) = s)
    (b : Cart u₂ G₂ G) (e' : u₂.pt (fiber L) = s)
    (f : SFT.aff qbar B ⟶ G₁.alg)
    (x y : Sol (.id qbar) B)
    (γ : Path (x.map (algebraMap qbar ℂ) : Sol (algebraMap qbar ℂ) B)
      (y.map (algebraMap qbar ℂ)))
    [PathConnectedSpace (Sol (algebraMap qbar ℂ) B)]
    (hz : G₁.affRun f (x.map (algebraMap qbar ℂ)) = 0)
    (d : reachesModel (geomBase L) a.alg b.alg f
      ((SFT.aff qbar B).ratEquiv x.affPt) ((SFT.aff qbar B).ratEquiv y.affPt)) :
    Reach ((b.d e').symm (a.d e (pathLog (γ.map (G₁.affRun f).continuous)))) := by
  obtain ⟨Y,c,g,i,j,_,_,w,hi,hj⟩ := d
  have := isAffine_of_isAffineHom Y.π
  have hs : Surjective c.hom :=
    MorphismProperty.of_isPullback (P := @Surjective) c.pb.flip
      ⟨Function.surjective_to_subsingleton _⟩
  have hd (z : Y.X) : Y.π.rdim z = 1 := by
    obtain ⟨z,rfl⟩ := hs.surj z
    rw [← Scheme.Hom.rdim_baseChange c.pb]
    exact SmoothCurve.rdim_aff _
  let r (z : Sol (algebraMap qbar ℂ) B) := c.ptEquiv' geom_fiber z.affPt
  have hr : Continuous r :=
    (c.hom.continuous_pt.comp (continuous_subtype_val.comp Sol.continuous_affPt)).subtype_mk _
  have : PathConnectedSpace (Y.pt (fiber L)) :=
    ((c.ptEquiv' geom_fiber).surjective.comp Sol.affPt_bijective.surjective).pathConnectedSpace hr
  have endpoint (z : Sol (.id qbar) B) (l : SFT.base (Sp L) ⟶ Y)
      (h : z.affPt.val.hom ≫ c.hom = geomBase L ≫ l.hom) :
      Y.ratMap (fiber L) (Y.ratEquiv.symm l) = r (z.map (algebraMap qbar ℂ)) := by
    refine Subtype.ext (Scheme.pt.ext ?_)
    rw [SFT.hom_ratMap, SFT.ratEquiv_symm_hom]
    change _ = (z.map (algebraMap qbar ℂ) : Sol (algebraMap qbar ℂ) B).affPt.val.hom ≫ c.hom
    rw [← Sol.affPt_ratMap, SFT.hom_ratMap, Category.assoc, h, ← Category.assoc,
      ← geom_fiber]
    rfl
  have hw (z) : G₂.run g (r z) = (b.pt e').symm (a.pt e (G₁.affRun f z)) := by
    apply (b.pt e').injective
    rw [AddEquiv.apply_symm_apply]
    refine pt.ext (Scheme.pt.ext ?_)
    change ((z.affPt.val.hom ≫ c.hom) ≫ g.hom) ≫ b.alg.hom =
      (z.affPt.val.hom ≫ f.hom) ≫ a.alg.hom
    simp only [Category.assoc, w]
  have h := reach_of_scheme hd _ _
    ((γ.map hr).cast (endpoint x i hi) (endpoint y j hj)) g
    (by rw [endpoint x i hi, hw, hz, map_zero, map_zero])
  rw [← pathLog_cart, ← pathLog_cart_symm]
  exact Eq.mp (congrArg Reach (pathLog_congr (fun _ => hw _))) h

end Descent
end AGp

namespace Exponential.Peak

variable {K L : IntermediateField ℚ ℂ}

public abbrev incBase (h : K ≤ L) : Sp L ⟶ Sp K :=
  Sp.map (IntermediateField.inclusion h).toRingHom

public lemma inc_fiber (h : K ≤ L) : (incBase h).pt (fiber L) = fiber K := by
  simp [incBase, fiber]; rfl

public lemma inc_bar [NumberField K] [NumberField L] (h : K ≤ L) :
    (incBase h).pt (bar L) = bar K := by
  simp [incBase, bar]; rfl

end Exponential.Peak

namespace AGp

open Spread

lemma reach_spread {I : Type} [Preorder I] [IsDirectedOrder I]
    [BasicFacts.{0}] (S : Tower (WithTop I)) [S.Good] (c : I)
    (X : SFT (S.obj c)) (hx : IsFP X.π)
    (B : SFT (S.obj ⊤)) (hb : IsFP B.π) (hs : Smooth B.π) (ha : IsAffineHom B.π)
    (f : B ⟶ X.baseChange (S.map le_top))
    (x y : SFT.base _ ⟶ B) :
    ∃ (l : I) (h : c ≤ l),
      reachesModel (S.map le_top) (X.cart (S.map le_top))
        (X.cart (S.map (WithTop.coe_le_coe.mpr h))) f x y := by
  obtain ⟨d, hd, D, ⟨U⟩⟩ := (spread_obj_from S B hb c).exists
  let base (i : Scope d) : S.obj i.idx ⟶ S.obj c :=
    S.map ((WithTop.coe_le_coe.mpr hd).trans i.le)
  have fixed : FixedBase S base := fun _ _ _ => S.map_comp ..
  let V := fixed.baseChange X hx
  obtain ⟨l, hl, ⟨⟨⟨g,hg⟩, ⟨p,hp⟩⟩, ⟨q,hq⟩⟩, sm, aff⟩ :=
    ((((U.spread_hom V f).and
      ((Unif.base _ _).spread_hom U x)).and
      ((Unif.base _ _).spread_hom U y)).and
      ((U.spread @Smooth hs).from_scope.and (U.spread @IsAffineHom ha).from_scope)).exists
  have t := le_top (a := (⊥ : Scope l))
  refine ⟨l, hd.trans hl, D.val (Scope.up hl ⊥), (U.res hl).cart t, g.val ⊥, p.val ⊥,
    q.val ⊥, sm ⊥, aff ⊥, ?_, hp t, hq t⟩
  have hw := fixed.unif_comp (fun i => X.cart (base i)) hx (Scope.mono_up hl t)
  exact (congrArg (f.hom ≫ ·) hw.symm).trans ((hg t).eq_assoc _)

open Exponential.Peak Spread ComplexNF

variable [ExpTheory] [BasicFacts.{0}] {K : IntermediateField ℚ ℂ} [NumberField K]
  {G : AGp (Sp K)}

omit [ExpTheory] [BasicFacts] in
private lemma fp' {k : Type} [Field k] (X : SchFT k) : IsFP X.π := by
  have : LocallyOfFinitePresentation X.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  constructor

omit [ExpTheory] in
lemma spread_nf (X : SchFT K) (B : SchFT qbar) (hs : Smooth B.π) (ha : IsAffineHom B.π)
    (f : B ⟶ X.baseChange (geomBase K)) (x y : SFT.base _ ⟶ B) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      reachesModel (geomBase L) (X.cart (geomBase K)) (X.cart (incBase h)) f x y := by
  let c : ComplexNF := ⟨K, inferInstance⟩
  obtain ⟨l,h,d⟩ := reach_spread tower c X (fp' _) B (fp' _) hs ha f x y
  exact ⟨l.field, inferInstance, h, d⟩

omit [BasicFacts] in
lemma nf_geom_aux {G₁ : AGp (Sp qbar)} (a : Cart (geomBase K) G₁ G)
    (v : G₁.Lie (fiber qbar)) (hv : Reach v)
    (step : ∀ (B : SchFT qbar), Smooth B.π → IsAffineHom B.π →
      ∀ (f : B ⟶ G₁.alg) (x y : SFT.base _ ⟶ B),
        ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
          reachesModel (geomBase L) a.alg (G.cart (incBase h)).alg f x y) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      Reach (((G.cart _).d (inc_fiber h)).symm (a.d geom_fiber v)) := by
  obtain ⟨A, _, _, _, f, x, y, γ, _, hz, rfl⟩ := hv
  let B := SFT.aff qbar A
  obtain ⟨L,_,h,d⟩ :=
    step B (SmoothCurve.smooth_aff ..) inferInstance
      f (B.ratEquiv x.affPt) (B.ratEquiv y.affPt)
  exact ⟨L, inferInstance, h, reach_descend _ _ _ _ f x y γ hz d⟩

lemma reach_nf_of_geom (v : (G.baseChange (geomBase K)).Lie (fiber qbar)) (hv : Reach v) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      Reach (((G.cart _).d (inc_fiber h)).symm ((G.cart _).d geom_fiber v)) := by
  exact nf_geom_aux _ _ hv (spread_nf G.alg)

public theorem reach_nf [CurvePathGeneration] (hG : G.Good)
    (v : G.Lie (fiber K)) (y : G.ratPt) (hy : G.exp _ v = G.ratMap _ y) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      Reach (((G.cart _).d (inc_fiber h)).symm v) := by
  let a := G.cart (geomBase K)
  rw [← (a.d geom_fiber).apply_symm_apply v]
  have := (hG.baseChange (geomBase K)).smooth
  refine reach_nf_of_geom _ (reach_of_exp_rat _ (a.liftRat y) ?_)
  apply (a.pt geom_fiber).injective
  simp [hy]

end AGp

namespace Exponential.Peak

open AGp Drive

variable {K L : IntermediateField ℚ ℂ} {ι : Type} [ExpTheory]
variable (P : Peak K ι) {h : K ≤ L} {G : AGp (Sp L)} (g : G.Good)
  (c : AGp.Cart (incBase h) G P.G)

def scalarExtend : Peak L ι where
  G := G
  good := g
  r := P.r
  j := c.liftRat.comp P.j
  bijective :=
    (c.bijective_comparison_iff (inc_fiber h) (fun _ => rfl)).mpr P.bijective
  b := P.b.map (c.dLambda (inc_fiber h) (fun _ => rfl)).symm
  d := c.liftBasis P.d

def scCart : AGp.Cart (incBase h) (P.scalarExtend g c).G P.G :=
  c

def scEquiv : (P.scalarExtend g c).Lambda ≃ₗ[ℤ] P.Lambda :=
  (P.scCart g c).dLambda (inc_fiber h) (fun _ => rfl)

lemma sc_b : (P.scalarExtend g c).b = P.b.map (P.scEquiv g c).symm := rfl

lemma sc_log (v : (P.scalarExtend g c).Lambda) :
    (P.scEquiv g c v).log = (P.scCart g c).d (inc_fiber h) v.log := rfl

lemma sc_bC : (P.scalarExtend g c).bC = P.bC.map ((P.scCart g c).d (inc_fiber h)).symm := by
  ext1 i
  apply ((P.scCart g c).d (inc_fiber h)).injective
  rw [bC_apply, ← sc_log, sc_b]
  simp

lemma sc_dC : (P.scalarExtend g c).dC = P.dC.map ((P.scCart g c).d (inc_fiber h)).symm := by
  ext1 i
  apply ((P.scCart g c).d (inc_fiber h)).injective
  have : (P.scalarExtend g c).d = (P.scCart g c).liftBasis P.d := rfl
  simp [this]

lemma sc_residue (n : ℕ) (v : (P.scalarExtend g c).Lambda) :
    P.residue n (P.scEquiv g c v) = (P.scalarExtend g c).residue n v := by
  ext i
  simp [residue, sc_b]

variable [NumberField K] [NumberField L]

lemma sc_rep {n} (x : ι → ZMod n) (a : (P.scalarExtend g c).Points) (u : (P.scalarExtend g c).L) :
    (P.scalarExtend g c).Rep x a u ↔ P.Rep x ((P.scCart g c).pt (inc_bar h) a) u := by
  unfold Rep
  rw [← (P.scEquiv g c).exists_congr_right]
  refine exists_congr fun v => ?_
  rw [show (P.scEquiv g c).toAddEquiv.toEquiv v = P.scEquiv g c v from rfl]
  rw [sc_residue, sc_log, ← map_smul, ← Cart.pt_exp]
  have hp : (P.scCart g c).pt (inc_fiber h) ((P.scalarExtend g c).G.includeBar a) =
      P.G.includeBar ((P.scCart g c).pt (inc_bar h) a) :=
    (P.scCart g c).pt_map (inc_bar h) (inc_fiber h) _ bar_complex bar_complex a
  rw [← hp, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable [DecidableEq ι] [Fintype ι] {V : Vertex K ι}

lemma sc_lambda (hv : P.IsLambda V) :
    (P.scalarExtend g c).IsLambda (V.baseChange h) where
  period := by
    rw [Vertex.baseChange_P, hv.period]
    apply Units.ext
    ext i j
    simp [Ω_val, sc_bC, sc_dC, Module.Basis.toMatrix_apply]
  gal σ x a u ha := by
    let τ := Subgroup.inclusion (GK_antitone h) σ
    rw [sc_rep] at ha ⊢
    rw [show (P.scCart g c).pt (inc_bar h) ((P.scalarExtend g c).G.galPt σ a) = P.G.galPt τ _ from
      (P.scCart g c).pt_map (inc_bar h) _ _ (bar_gal σ) (bar_gal τ) a]
    exact hv.gal τ ha

lemma sc_reach (hv : P.IsLambda V) (i : ι) (goodG : G.Good)
    (hr : Reach ((c.d (inc_fiber h)).symm (P.b i).log)) :
    ∃ Q : Peak L ι, Q.IsLambda (V.baseChange h) ∧ Reach (Q.b i).log := by
  refine ⟨P.scalarExtend goodG c, sc_lambda _ _ _ hv, ?_⟩
  rw [sc_b, Module.Basis.map_apply]
  exact hr

/-- After finite extension (and changing the datum accordingly), the path
logarithm construction realizes a desired basis vector. -/
public theorem IsLambda.reach [CurvePathGeneration] [Spread.BasicFacts.{0}]
    {P : Peak K ι} (hv : P.IsLambda V) (i : ι) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L) (Q : Peak L ι),
      Q.IsLambda (V.baseChange h) ∧ Reach (Q.b i).log := by
  obtain ⟨L, _, g, hr⟩ := reach_nf P.good _ _ (P.b i).exp_log
  exact ⟨L, inferInstance, g, sc_reach _ _ hv i (P.good.baseChange _) hr⟩

end Exponential.Peak
end OAI.NumberTheory.Transcendence

/-! ## Log increment and curve integral -/

namespace OAI.NumberTheory.Transcendence
open Curves CategoryTheory AlgebraicGeometry

namespace AGp

open Analytic Filter Topology

variable {k : Type} [Field k] {G : AGp (Sp k)}
variable {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

section

variable (G)

/-- Evaluate f at the universal point. -/
def univRun (f : SFT.aff k A ⟶ G.alg) : G.pt (Sp.pt (algebraMap k A)) :=
  G.mkPt ⟨f.hom⟩ (Scheme.pt.ext f.over)

end

variable {σ : k →+* ℂ} (f : SFT.aff k A ⟶ G.alg)

lemma hol_affRun (x : Sol σ A) : HolAt (G.affRun f) x :=
  (regAt_run _ _).comp x.regAt_affPt

variable [ExpTheory]

lemma eval_oneForm (L : Module.Dual k G.ratLie)
    {p : ℂ → Sol σ A} {z} (hp : HolAt p z)
    {l : ℂ → G.Lie (Sp.pt σ)} {w} (hl : HasDerivAt l w z)
    (b : G.pt (Sp.pt σ))
    (hb : ∀ᶠ t in 𝓝 z, G.affRun f (p t) = b + G.exp _ (l t)) :
    (oneForm σ (invariant L (G.univRun f))).eval p z = extendDual (Sp.pt σ) L w := by
  let v : Ω[A⁄k] →ₛₗ[(p z).toRingHom] ℂ :=
    { toFun := fun ω => (oneForm σ ω).eval p z
      map_add' := by intros; simp
      map_smul' := by intros; simp [oneForm_eval_smul] }
  refine eval_invariant_exp_deriv L (G.univRun f) (fun t => (p t).toRingHom)
    ?_ v ?_ hl b hb
  · intro t
    rw [Sp.pt_map]
    congr 1
    ext a
    simp
  · intro a
    simpa [v, oneForm_eval_D σ hp] using (analytic_eval hp a).differentiableAt.hasDerivAt

variable {x y z : Sol σ A}

@[expose] public def affLog (γ : πpath x y) : G.Lie (Sp.pt σ) :=
  Quotient.lift (fun p : Path x y => pathLog (p.map (G.affRun f).continuous))
    (fun _ _ h => homotopic_iff_log.mp (Path.Homotopic.map h _)) γ

public lemma affLog_mk (p : Path x y) :
    affLog f (.mk p) = pathLog (p.map (G.affRun f).continuous) := rfl

@[simp] public lemma exp_affLog (γ : πpath x y) :
    G.exp _ (affLog f γ) = G.affRun f y - G.affRun f x := by
  obtain ⟨p⟩ := γ
  exact exp_pathLog (p.map (G.affRun f).continuous)

@[simp] public lemma affLog_refl (x : Sol σ A) : affLog f (.refl x) = 0 :=
  pathLog_refl (G.affRun f x)

public lemma affLog_trans (γ : πpath x y) (δ : πpath y z) :
    affLog f (γ.trans δ) = affLog f γ + affLog f δ := by
  obtain ⟨p⟩ := γ
  obtain ⟨q⟩ := δ
  change affLog f (.mk (p.trans q)) = _
  rw [affLog_mk, Path.map_trans, pathLog_trans]
  rfl

lemma affLog_deriv (L : Module.Dual k G.ratLie) (γ : πpath x y) :
    HasPathDerivAt (fun _ δ => extendDual (Sp.pt σ) L (affLog f δ)) γ
      (oneForm σ (invariant L (G.univRun f))).eval := by
  obtain ⟨e,he,w⟩ := add_exp_chart (G.affRun f x) (affLog f γ)
  have hw : e (affLog f γ) = G.affRun f y := by rw [w]; simp
  have hy : G.affRun f y ∈ e.target := hw ▸ e.map_source he
  let U := G.affRun f ⁻¹' e.target
  have hu : U ∈ 𝓝 y := (G.affRun f).continuous.continuousAt (e.open_target.mem_nhds hy)
  let l := e.symm ∘ G.affRun f
  have hl (t) (ht : t ∈ U) : G.affRun f t = G.affRun f x + G.exp _ (l t) :=
    (show e (l t) = _ from e.right_inv ht).symm.trans (congrFun w _)
  have hol (t) (ht : t ∈ U) : HolAt l t :=
    (e.symm_regAt ht).comp (hol_affRun f t)
  refine ⟨fun t => extendDual (Sp.pt σ) L (l t), ⟨U,hu,?_⟩, ?_⟩
  · intro z p hp
    beta_reduce
    have hc : Continuous (fun t => l (p t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (hol _ (hp t)).continuousAt.comp p.continuous.continuousAt)
    rw [affLog_trans, affLog_mk, pathLog_eq_sub _ hc (fun t => (hl _ (hp t)).symm),
      p.source, p.target, show l y = affLog f γ by
        unfold l
        rw [Function.comp_apply, ← hw, e.left_inv he], add_sub_cancel]
  · rintro p z rfl hp
    have hd := ((hol (p z) hy).comp hp).analyticAt.differentiableAt.hasDerivAt
    rw [eval_oneForm f L hp hd (G.affRun f x)
      ((hp.continuousAt.tendsto.eventually (eventually_mem_set.mpr hu)).mono
        (fun _ h => hl _ h))]
    exact (extendDual (Sp.pt σ) L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hd

lemma regularWord_affLog [IsAnalyticCurve (Sol σ A)]
    (L : Module.Dual k G.ratLie) (γ : πpath x y) :
    regularWord γ [invariant L (G.univRun f)] = extendDual (Sp.pt σ) L (affLog f γ) := by
  revert y
  apply PathFn.unique_all
  · simp [regularWord]
  · exact fun _ δ => ⟨_, single_deriv .., affLog_deriv f L δ⟩

variable {ι : Type}

omit [ExpTheory] in
lemma extended_coord (D : Module.Basis ι k G.ratLie) (i : ι) :
    extendDual (Sp.pt σ) (D.coord i) = (extendBasis (Sp.pt σ) D).coord i :=
  LinearMap.ext_on_range (G.span_extend _) (by simp)

/-- Log increments are represented by regular differentials. -/
public lemma exists_regularWord_affLog [IsAnalyticCurve (Sol σ A)]
    (D : Module.Basis ι k G.ratLie) (i : ι) :
    ∃ ω : Ω[A⁄k], ∀ (x y : Sol σ A) (γ : πpath x y),
      regularWord γ [ω] = (extendBasis (Sp.pt σ) D).repr (affLog f γ) i := by
  refine ⟨invariant (D.coord i) (G.univRun f), fun _ _ γ => ?_⟩
  rw [regularWord_affLog, extended_coord]
  rfl

variable [CurveTopo] [IteratedComparison]

public lemma Reach.mem_periods {v : G.Lie (Sp.pt σ)} (hv : Reach v)
    (hσ : ∀ x, σ x ∈ qbar) (D : Module.Basis ι k G.ratLie) (i : ι) :
    (extendBasis (Sp.pt σ) D).repr v i ∈ periods := by
  obtain ⟨A, _, _, _, f, x, y, γ, -, -, rfl⟩ := hv
  have : IsAnalyticCurve (Sol σ A) := analyticCurve
  obtain ⟨ω,h⟩ := exists_regularWord_affLog (σ := σ) f D i
  rw [← affLog_mk, ← h]
  exact regularWord.mem_periods _ _ (fun _ => hσ _) (fun _ => hσ _)

public theorem log_periods [CurvePathGeneration] {G : AGp (Sp qbar)}
    (v : G.Lie qbarPt) (y : G.ratPt) (h : G.exp _ v = G.ratMap _ y)
    (D : Module.Basis ι qbar G.ratLie) (i : ι) :
    (extendBasis qbarPt D).repr v i ∈ periods := by
  have := ExpTheory.cartier G
  exact (reach_of_exp_rat v y h).mem_periods (fun t => t.property) _ _

end AGp

open AGp Matrix Groups

variable [CurvePathGeneration] [ExpTheory] [CurveTopo] [IteratedComparison]

namespace Exponential

open Drive

variable [Spread.BasicFacts.{0}]

public theorem Peak.IsLambda.P_mem_periods {K : IntermediateField ℚ ℂ} [NumberField K]
    {ι : Type} [DecidableEq ι] [Fintype ι] {P : Peak K ι} {V : Vertex K ι}
    (h : P.IsLambda V) (i j) : V.P i j ∈ periods := by
  obtain ⟨L, _, e, Q, hV, hr⟩ := h.reach j
  rw [← V.baseChange_P e, hV.period]
  rw [Q.Ω_val, Module.Basis.toMatrix_apply, Q.bC_apply]
  exact hr.mem_periods (fun x => (inclQbar L x).property) _ _

public theorem PeakPeriods.assemblyStep : PeakPeriods := by
  rintro K _ ι _ _ P _ ⟨V,hv,rfl⟩ i j
  have hm : matrixField qbar (glDual V.P) ≤ periodField := by
    rw [matrixField_glDual, matrixField_le_iff]
    exact fun _ _ => IntermediateField.subset_adjoin _ _ (hv.P_mem_periods ..)
  have ht : tatePeriod ∈ periodField :=
    log_mem_periodField (by rw [tatePeriod, Complex.exp_two_pi_mul_I]; exact one_mem _)
  exact mul_mem ht (matrixField_le_iff.mp hm i j)

end Exponential

open scoped TensorProduct

namespace OneMotive.Frame

variable {M : OneMotive qbar} {n : Type} [DecidableEq n] [Fintype n]
  {f : M.Frame n} {X : HSys n}

public theorem Model.P_vec_periods (h : f.Model X) (x : M.Lattice) (i : n) :
    (X.P.val *ᵥ f.vec x) i ∈ periods := by
  rw [← f.dr.symm_apply_apply (X.P.val *ᵥ f.vec x)]
  exact log_periods _ _ (h.exp x) f.D i

theorem Model.P_mem_curve_period (h : f.Model X) (i j : n) :
    X.P i j ∈ periodField := by
  let b : M.Betti →ₗ[ℚ] (n → ℂ) :=
    (LinearMap.piMap (fun _ => Algebra.linearMap ℚ ℂ)).comp f.B.toLinearMap
  have hb : b (f.B.symm (Pi.single j 1)) = Pi.single j 1 := by
    ext; simp [b, Pi.single_apply]
  suffices ∀ v, (X.P.val *ᵥ b v) i ∈ periodField by
    simpa [hb] using this (f.B.symm (Pi.single j 1))
  intro v
  induction v using TensorProduct.inductionOn with
  | add _ _ hv hw =>
      rw [map_add, mulVec_add]
      exact add_mem hv hw
  | tmul q x =>
      rw [show q ⊗ₜ[ℤ] x = q • ((1 : ℚ) ⊗ₜ[ℤ] x) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [map_smul, mulVec_smul]
      rw [Pi.smul_apply, Rat.smul_def]
      exact mul_mem (by simp) (IntermediateField.subset_adjoin _ _ (h.P_vec_periods x i))

end OneMotive.Frame

namespace MixedTate

public theorem OneMotivicCurvePeriods.assemblyStep : OneMotivicCurvePeriods := by
  rw [OneMotivicCurvePeriods, IsOneMotivic, RSys.Pred.periodField_generate,
    RSys.Pred.periodField_le_iff]
  rintro n _ _ X ⟨M,f,h⟩
  exact matrixField_le_iff.mpr h.P_mem_curve_period

end MixedTate
end OAI.NumberTheory.Transcendence
