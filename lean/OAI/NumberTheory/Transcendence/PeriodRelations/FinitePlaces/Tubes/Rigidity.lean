module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.EtaleRigidity
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
import OAI.RingTheory.HenselianPair.Lifting

/-!
# Rigidity

Low: deduce (Gabber rigidity) via the same strategy as for proper base change
in `Deep.PBC.SpecialVanishing`. AIC-cover vanishing on low fibers of
normalizations reduces to lifting idempotents across p.
High: smooth generic and continuity.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
open Deep.PBC Spread Et CategoryTheory Limits AlgebraicGeometry

universe u
variable {A : Type} [CommRing A] {p : ℕ} {X Y : Scheme.{0}}

namespace Gabber

/-! ## Connectedness -/

open Polynomial in
lemma trivial_idempotent [IsDomain A] (I : Ideal A) [HenselianRing A I]
    {e : A ⧸ I} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective e
  let f : Polynomial A := Polynomial.X * (Polynomial.X - C 1)
  have em : f.eval x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [f, hx, mul_sub, he.eq]
  have ed : IsUnit (Ideal.Quotient.mk I ((derivative f).eval x)) := by
    apply IsUnit.of_mul_eq_one (e+e-1)
    simp [f, hx]
    linear_combination 4 * he.eq
  obtain ⟨a, ha, ha'⟩ := HenselianRing.is_henselian f (monic_X.mul (monic_X_sub_C 1)) x em ed
  rw [← hx, ← Ideal.Quotient.eq.mpr ha']
  simp [f, IsRoot.def, sub_eq_zero] at ha
  rcases ha with rfl | rfl <;> simp

lemma connected [IsDomain A] (I : Ideal A) [HenselianRing A I] :
    ConnectedSpace (Sp (A ⧸ I)) := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    ((HenselianRing.jac.trans_lt (lt_top_iff_ne_top.mpr (mt Ideal.jacobson_eq_top_iff.mp bot_ne_top))).ne)
  have : PreconnectedSpace (Sp (A ⧸ I)) :=
    (SchemeIdempotent.preconnected_iff _).mpr (fun e he => by
      have h := trivial_idempotent I (he.map Sp.global.symm)
      simpa using h)
  exact ⟨inferInstance⟩

lemma aic [IsAffine Y] (h : Deep.IsAIC Γ(Y, ⊤)) (p : ℕ) : AICCover p Y := by
  refine ⟨⊤, ⊤, sup_idem _, ?_⟩
  change _ ∧ _ ∧ IsAffineOpen (⊤ ⊓ ⊤ : Y.Opens) ∧ _ ∧ _ ∧ _ ∧
    Decomposable p (res (le_top (α := Y.Opens))) (res le_top)
  rw [inf_idem]
  have ha := isAffineOpen_top Y
  refine ⟨ha, ha, ha, h, h, h, fun f => ⟨f, 0, fun P => ?_⟩⟩
  simp [res]

lemma special [IsAffine X] [AlgebraicGeometry.IsIntegral Y]
    [HenselianRing Γ(X, ⊤) (Ideal.span {(p : Γ(X, ⊤))})]
    (f : Y ⟶ X) [IsIntegralHom f] (h : Deep.IsAIC Γ(Y, ⊤)) (l : ℕ) :
    ∃ Z, ∃ j : Z ⟶ Y, ∃ g,
      IsPullback j g f ((low p).incl X) ∧ ConnectedSpace Z ∧ AICCover l Z := by
  have := isAffine_of_isAffineHom f
  let I := Ideal.span {(p : Γ(Y, ⊤))}
  have : HenselianRing Γ(Y, ⊤) I := by
    simpa [I, Ideal.map_span] using RingTheory.HenselianPair.integral (Ideal.span {(p : Γ(X, ⊤))})
      _ (isIntegral_appTop_of_universallyClosed f)
  let k := Sp.map (Ideal.Quotient.mk I)
  let j := k ≫ Y.isoSpec.inv
  have H : RegionMap (Low p) k := low_map_quot _
  have r : RegionMap (Low p) j :=
    ⟨H.mem, fun _ _ hp => Y.isoSpec.inv.pt_bijective.comp (H.bij hp)⟩
  refine ⟨_, j, _, (((low p).region X).isPullback r ((low p).lift_incl (j ≫ f) r.mem)).flip,
    connected I, aic ?_ l⟩
  exact (h.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).of_surjective
    Sp.global.toRingHom Sp.global.surjective

/-! ## Dévissage via normalizations -/

variable [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}] [EtIntegralBC.{0}]

lemma test [IsAffine X]
    [HenselianRing Γ(X, ⊤) (Ideal.span {(p : Γ(X, ⊤))})]
    (x : X.GeomPt) (l : ℕ) [Fact l.Prime] :
    (EtSite.map ((low p).incl X)).Compare (EtSite.test x.hom l) := by
  apply (test_geom_norm _ x.hom l).mpr
  obtain ⟨Z, j, g, sq, hc, h⟩ :=
    special (p := p) x.hom.fromNormalization (aic_normalization x.hom _) l
  have bd := (coeff_isGE (ZMod l) x.hom.normalization).boundedBelow
  apply ((EtIntegralBC.bc sq bd).compare_iff bd).mp
  apply (Geom.Compare.iff_arrow (CxSh.Arrow.const _ (.id _)) rfl
    (fun _ _ => Function.bijective_id)).mpr
  change (pull (ZMod l) j).Qiso
  apply (augMap_normalization (ZMod l) x.hom).cancel_right
  rw [pull_augMap]
  exact h.qiso

end Gabber

public theorem RigidityTorsion.assemblyStep
    [HenFacts] [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}] [EtIntegralBC.{0}]
    [EtCompareDevissage.{u, 1}]
    [SiteTower.Continuity.{1, 1, max 1 u, max 1 u, max 1 u}]
    [SiteTower.Continuity.{1, 1, 0, u, u}] :
    RigidityTorsion.{u} where
  low p X _ := by
    have := HenFacts.henselian p X
    refine EtCompareDevissage.of_killed _ (EtSite.cohCompactSite.{0, u} _) fun _ hn =>
      EtCompareDevissage.of_point _ (EtSite.cohCompactSite.{max 1 u, max 1 u} _) hn
        fun x l hl _ => ?_
    have : Fact l.Prime := ⟨hl⟩
    exact Gabber.test x l

public theorem integral_compare [EtIntegralBC.{u}] (M : Type u) [AddCommGroup M]
    (f : Y ⟶ X) [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (pull M f).Qiso :=
  (Geom.Compare.iff_arrow (CxSh.Arrow.const _ (.id _)) rfl
    (fun _ _ => Function.bijective_id)).mp
    (EtIntegralBC.compare f (coeff_isGE M X).boundedBelow)

lemma special_qiso [IsAffine X] [EtIntegralBC.{0}] [RigidityTorsion.{0}]
    {i : Y ⟶ X} (h : IsSpecial p i) {n : ℕ} (hn : 0 < n) :
    (pull (ZMod n) h.lift).Qiso := by
  let j := (low p).lift i h.low
  have e : j ≫ (low p).incl X = i := Zone.lift_incl ..
  have : IsClosedImmersion (j ≫ (low p).incl X) := e.symm ▸ h.closed
  have := IsClosedImmersion.of_comp j ((low p).incl X)
  have : Surjective j := by
    constructor
    intro x
    let a := Scheme.pt.mk (Scheme.fromSpecResidueField _ x)
    obtain ⟨y, hy⟩ := h.pt _ (low_zero p a) (((low p).incl X).pt a)
    have : j.pt y = a := ((low p).incl X).pt_injective (by rw [← Scheme.pt.pt_comp, e, hy])
    let s := IsLocalRing.closedPoint (Scheme.residueField _ x)
    exact ⟨y.hom s, (congrArg (fun z => z.hom s) this).trans (Scheme.fromSpecResidueField_apply ..)⟩
  rw [IsSpecial.lift, Hen.liftLow, pull_comp, pull_comp]
  refine (integral_compare _ j).comp ((integral_compare _ _).comp ?_)
  apply (Geom.Compare.iff_arrow (CxSh.Arrow.const _ (.id _)) rfl
    (fun _ _ => Function.bijective_id)).mp
  have hk : (coeff (ZMod n) (Hen p X)).KilledBy n := .of_scalar
  exact RigidityTorsion.low p X (coeff_isGE _ _).boundedBelow (hk.isTorsion hn)

/-! ## High -/

public theorem tower_qiso [EtCoherence] [SiteTower.Continuity.{1, 1, 0, u, u}]
    (M : Type u) [AddCommGroup M]
    {I : Type} [Preorder I] [OrderTop I] [Stages I]
    {T U : Tower I} [T.Good] [U.Good]
    (i : ∀ x, U.obj x ⟶ T.obj x)
    (w : ∀ {x y} (h : x ≤ y), U.map h ≫ i x = i y ≫ T.map h)
    (q : ∀ x, x ≠ ⊤ → (pull M (i x)).Qiso) : (pull M (i ⊤)).Qiso := by
  intro b
  have h {x y} (e : x ≤ y) (a : cohom M (T.obj x) b) :
      (pull M (U.map e)).H b ((pull M (i x)).H b a) =
      (pull M (i y)).H b ((pull M (T.map e)).H b a) := by
    simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp, w]
  refine (isHColim T M b).bijective _ ?_
  exact (IsDirectLimit.transfer_iff (fun x : Stage I => (pull M (i x)).H b) id
    (fun e => h e) (fun _ => h _) (fun x => q _ x.property b)
    Function.bijective_id).mpr (isHColim U M b)

public theorem Rigidity.assemblyStep
    [EtIntegralBC.{0}] [RigidityTorsion.{0}]
    [SmoothGeneric] [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}] :
    Rigidity where
  special := special_qiso
  high {R} _ _ _ K _ _ _ _ p _ {X} _ f _ {n} hn := by
    let S := system p X
    let z := Tubes.high p
    refine tower_qiso (ZMod n) (T := S.tower) (U := z.tower S.tower)
      (fun _ => z.incl _) (fun _ => z.map_incl _) (fun i hi => ?_)
    let g := S.proj i ≫ f
    have := (S.nhd hi).etale
    have : Smooth g := by unfold g; infer_instance
    have h : RegionMap z.r (Sp.map (algebraMap R K)) := high_map_loc p
    exact SmoothGeneric.qiso (h.isPullback (z.region _)
      (h.lift_comp (z.incl _ ≫ g) (z.mem _))).flip hn

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
