module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Resolution
public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Algebraization
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import all OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms.Comparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskDetection
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Fiber coefficients of relative de Rham classes

Coordinates in the chart basis commute with field extension and base change.
Continuity on a suitable complex slice suffices to reconstruct a unique basis
of relative logarithmic cohomology compatible with the filtration.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

open _root_.AlgebraicGeometry CategoryTheory Module
open PeriodRelations PeriodRelations.Marked PeriodRelations.LogCharts IteratedPeriods LogRecipe
open Cell

variable {W : MarkedBase} {n : Type} {E : MarkedPairFamily W n}
  {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L}
  {A B k l : Type} [CommRing A] [CommRing B] [Field k] [Field l]
  {q : Sp A ⟶ W.model.X} {Z : Cell (SchFT A)} {X : Cell (SNC A)}

namespace Augmentation
variable {t : A →+* B} (m : Fiber Z t) {x : B →+* k} {y : W.model.X.pt k}

lemma along_eq (e : Sp.map x ≫ Sp.map t ≫ q = y.hom) :
    Sp.map (x.comp t) ≫ q = y.hom := by rw [Sp.map_comp, Category.assoc, e]

lemma along_leg (T : Augmentation E q Z) (e : Sp.map x ≫ Sp.map t ≫ q = y.hom)
    (w : E.Fiber y) (z : Fiber m.cell x) :
    (T.along m).leg e w z = T.leg (along_eq e) w (m.comp z) := by
  apply w.cart.hom_ext_vert
  rw [leg_base, leg_base]
  simp [along, Fiber.comp, Fiber.comp']

lemma Computes.along {T : Augmentation E q Z} (h : T.Computes) : (T.along m).Computes := by
  intro _ _ s x y e w z
  rw [along_leg]
  exact h s _ _ _

end Augmentation

namespace ChartFactorization
variable {T : Augmentation E q Z}
variable (v : ChartFactorization P q) (C : DeRhamChart E P) (h : T.Computes)
variable (s : k →+* ℂ) {x : A →+* k}

/-- The fiber basis on a computing augmentation. -/
def fiberClass {y : W.model.X.pt k} (p : P.PointOver y) (e : x.comp v.r = p.hom)
    (w : E.Fiber y) (z : Fiber Z x) : Basis n k (z.cell.HD E.degree) :=
  (C.basis s p w).map (.ofBijective _ (h s (v.at_pin p e) w z))

lemma fiberClass_apply {y : W.model.X.pt k} (p : P.PointOver y) (e : x.comp v.r = p.hom)
    (w : E.Fiber y) (z : Fiber Z x) (j) :
    v.fiberClass C h s p e w z j =
      pullD E.degree (T.leg (v.at_pin p e) w z) (C.basis s p w j) := by
  unfold fiberClass
  rw [Basis.map_apply]
  rfl

variable [Fintype n]

/-- Coefficients in this basis, with standard choice of fibers. -/
def fiberCoordinates (x : A →+* k) : Z.HN E.degree →ₛₗ[x] (n → k) :=
  (v.fiberClass C h s (P.pointOver _) rfl (E.fiber _) (Fiber.std Z x)).equivFun.toLinearMap.comp
    ((Fiber.std Z x).evalN E.degree)

lemma coeff_iff {M : Type*} [AddCommGroup M] [Module A M]
    (b : Basis n A M) (a : n → A) (c : M) :
    b.equivFun c = a ↔ c = ∑ j, a j • b j := by
  rw [← b.equivFun.symm.injective.eq_iff, LinearEquiv.symm_apply_apply, b.equivFun_symm_apply]

variable [DecidableEq n] {C} {U : P.Frame n} (valid : C.IsCompatible U)

include valid

lemma carries (a : Z.HN E.degree) (t : l →+* ℂ)
    {x' : A →+* l} (u : k →+* l) (e : u.comp x = x')
    {y' : W.model.X.pt l} (p' : P.PointOver y') (e' : x'.comp v.r = p'.hom)
    (w' : E.Fiber y') (z' : Fiber Z x') :
    (v.fiberClass C h t p' e' w' z').equivFun (z'.evalN E.degree a) =
      u ∘ (v.fiberCoordinates C h s x a) := by
  subst x'
  let z := Fiber.std Z x
  obtain ⟨zz, rfl⟩ : ∃ zz : Fiber z.cell u, z.comp zz = z' :=
    ⟨_, z.comp'_lift z' u rfl⟩
  let p := P.pointOver (x.comp v.r)
  let w := E.fiber (P.f.pt (Sp.pt (x.comp v.r)))
  have comm :
      zz.π.Comm (w.baseChange w' u (p.map_eq u p' e'))
        (T.leg (v.at_pin p' e') w' (z.comp zz)) (T.leg (v.at_pin p rfl) w z) := by
    apply w.cart.hom_ext
    rw [Along.lcomp_base, Category.assoc, MarkedPairFamily.Fiber.baseChange_base,
      Along.rcomp_base, Category.assoc, T.leg_base, T.leg_base]
    simp [Fiber.comp, Fiber.comp']
  have hz := (coeff_iff (v.fiberClass C h s p rfl w z) (v.fiberCoordinates C h s x a)
    (z.evalN E.degree a)).mp rfl
  rw [coeff_iff, ← Fiber.pullD_evalN, hz, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ, fiberClass_apply v C h s p rfl w z, ← comm.pullD,
    valid.baseChange s t u p p' e', fiberClass_apply]
  rfl

lemma fiberCoordinates_eq (a : Z.HN E.degree)
    {y : W.model.X.pt k} (p : P.PointOver y) (e : x.comp v.r = p.hom)
    (w : E.Fiber y) (z : Fiber Z x) :
    v.fiberCoordinates C h s x a =
      (v.fiberClass C h s p e w z).equivFun (z.evalN E.degree a) :=
  (v.carries h s valid a s (.id _) rfl p e w z).symm

lemma fiberCoordinates_map (a : Z.HN E.degree) (t : l →+* ℂ)
    {x' : A →+* l} (u : k →+* l) (e : u.comp x = x') :
    u ∘ v.fiberCoordinates C h s x a = v.fiberCoordinates C h t x' a :=
  (v.carries h s valid a t u e (P.pointOver _) rfl (E.fiber _) (Fiber.std ..)).symm

lemma fiberCoordinates_along (a : Z.HN E.degree) {t : A →+* B} (m : Fiber Z t) (y : B →+* k) :
    (v.along t).fiberCoordinates C (h.along m) s y (m.π.pullN E.degree a) =
      v.fiberCoordinates C h s (y.comp t) a := by
  let p := P.pointOver ((y.comp t).comp v.r)
  let w := E.fiber (P.f.pt (Sp.pt ((y.comp t).comp v.r)))
  let z := Fiber.std m.cell y
  rw [(v.along t).fiberCoordinates_eq (h.along m) s valid _ p rfl w z,
      v.fiberCoordinates_eq h s valid _ p rfl w (m.comp z), Fiber.evalN_comp]
  have hb : (v.along t).fiberClass C (h.along m) s p rfl w z =
      v.fiberClass C h s p rfl w (m.comp z) := by
    ext j
    rw [fiberClass_apply (v.along t) C (h.along m) s p rfl w z,
      fiberClass_apply v C h s p rfl w (m.comp z), T.along_leg]
  rw [hb]

end ChartFactorization

namespace ChartFactorization
variable (v : ChartFactorization P q) {C : DeRhamChart E P} {T : Augmentation E q (inside X)} (h : T.Computes)
variable [Fintype n] [DecidableEq n]

variable {b : Basis n A (LH X E.degree)}

lemma shows_iff {U : P.Frame n} (valid : C.IsCompatible U) :
    v.Shows C T b ↔ ∀ {k : Type} [Field k] (s : k →+* ℂ) (x : A →+* k) (j : n),
      v.fiberCoordinates C h s x (restrictClass X (b j)) = Pi.single j 1 := by
  constructor
  · intro hb _ _ s x j
    let p := P.pointOver (x.comp v.r)
    rw [v.fiberCoordinates_eq h s valid _ p rfl (E.fiber _) (Fiber.std ..), ← hb s p rfl (E.fiber _),
      ← fiberClass_apply v C h s p rfl]
    rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_eq_pi_single]
  · intro hb _ _ s x y p e w z j
    rw [← fiberClass_apply v C h s p e]
    apply (v.fiberClass C h s p e w z).equivFun.injective
    rw [← v.fiberCoordinates_eq h s valid, hb]
    rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_eq_pi_single]

omit [Fintype n] [DecidableEq n] in
lemma shows_bc [IsRegularRing B] (bundle : FilteredBundle X) (t : A →+* B)
    (hb : v.Shows C T b) :
    (v.along t).Shows C (T.base t) ((bundle.bc t E.degree).basis b) := by
  intro _ _ s x y p e w z j
  unfold Augmentation.base
  rw [T.along_leg, hb s p e, Fiber.evalN_comp, IsBC.basis_apply]
  exact congrArg _ (Cx.square_H_apply (LogRecipe.square X t) _)

end ChartFactorization

end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
end

/-! ## Algebraization criterion for fiber coordinates

Test split inclusions and compare flags on complex points. Specialization on
a wide slice then promotes the fiber coordinates to regular functions.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

open _root_.AlgebraicGeometry CategoryTheory Module
open PeriodRelations PeriodRelations.Marked PeriodRelations.LogCharts IteratedPeriods LogRecipe
open Cell LogForms

variable {W : MarkedBase} {n : Type} {E : MarkedPairFamily W n}
  {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L}
  {A B k l : Type} [CommRing A] [CommRing B] [Field k] [Field l]
  {q : Sp A ⟶ W.model.X} {Z : Cell (SchFT A)} {X : Cell (SNC A)}

attribute [local irreducible] Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

variable [Fintype n]

public lemma detect [Algebra k A] [Algebra.Smooth k A] (σ : k →+* ℂ) {a b : A}
    (e : ∀ x : Sol σ A, x a = x b) : a = b := by
  let := σ.toAlgebra
  have := isReduced_of_smooth k A
  refine sub_eq_zero.mp (isNilpotent_of_forall_complexPoint_eq_zero (K := k) (fun f => ?_)).eq_zero
  rw [map_sub, sub_eq_zero]
  exact e (Sol.equivAlgHom.symm f)

section LinearTests
variable [Algebra k A] [Algebra.Smooth k A] (σ : k →+* ℂ)
  {M : Type} [AddCommGroup M] [Module A M]
  (f : M →ₗ[A] (n → A)) (g : (n → A) →ₗ[A] M)
  (retract : ∀ x, f (g (f x)) = f x)
include retract in
lemma test_range (a : n → A) :
    a ∈ f.range ↔ ∀ x : Sol σ A,
      x ∘ a ∈ f.range.spanMap (vecBC x.toRingHom).linearMap := by
  refine ⟨fun h x => Submodule.mem_spanMap_of_mem (vecBC x.toRingHom).linearMap h,
    fun h => ⟨g a, funext (fun j => detect σ (fun x => ?_))⟩⟩
  let bv := vecBC (n := n) x.toRingHom
  let e := bv.lift (bv.linearMap.comp (f ∘ₗ g))
  have ev (a) : e (x ∘ a) = x ∘ f (g a) := bv.lift_apply _ _
  have ker : f.range.spanMap bv.linearMap ≤ (e - .id).ker := by
    rw [Submodule.spanMap_le_iff_le_comap]
    rintro _ ⟨m,rfl⟩
    change e (x ∘ f m) - x ∘ f m = 0
    rw [ev, retract, sub_self]
  exact congrFun ((ev a).symm.trans (sub_eq_zero.mp (ker (h x)))) j

attribute [local instance] Ideal.Quotient.field

include σ in
lemma test_bijective [Module.Finite A M]
    (h : ∀ {l : Type} [Field l] (_ : l →+* ℂ) (x : A →+* l),
      IsBC x (fun a => x ∘ f a)) :
    Function.Bijective f := by
  have hf : split f := by
    let := σ.toAlgebra
    refine split_of_good f (fun I _ => ?_)
    let x := Ideal.Quotient.mk I
    have : Module.Finite k (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
    let τ : A ⧸ I →ₐ[k] ℂ := IsAlgClosed.lift
    exact splits_test f LinearMap.id (h τ.toRingHom x) (vecBC x)
      (fun _ => rfl) Function.injective_id
  obtain ⟨g, hg⟩ := hf
  have left : Function.LeftInverse g f := DFunLike.congr_fun hg
  refine ⟨left.injective, fun a => (test_range σ f g
    (fun x => congrArg f (left x)) a).mpr (fun x => ?_)⟩
  rw [span_range _ LinearMap.id (h (.id ℂ) x.toRingHom) _ (fun _ => rfl)]
  exact ⟨_, rfl⟩

end LinearTests

namespace ChartFactorization
variable [DecidableEq n] [Geo.Mixed]
  (v : ChartFactorization P q) {C : DeRhamChart E P} {U : P.Frame n} (valid : C.IsCompatible U)
  {T : Augmentation E q (inside X)} (h : T.Computes) (bundle : FilteredBundle X)

include valid bundle

-- Fiber coordinates on LH are base change by comparison with
-- log classes on the field fiber.
lemma fiberCoordinates_isBC (s : l →+* ℂ) (x : A →+* l) :
    IsBC x (fun a => v.fiberCoordinates C h s x (restrictClass X a)) := by
  let z := fiber X x
  let p := P.pointOver (x.comp v.r)
  let w := E.fiber (P.f.pt (Sp.pt (x.comp v.r)))
  let b := v.fiberClass C h s p rfl w z
  let f := (LinearEquiv.ofBijective _ ((outer X x).bijective_fromLog s E.degree)).trans b.equivFun
  have e : (fun a => v.fiberCoordinates C h s x (restrictClass X a)) =
      (fun a => f ((base X x).H E.degree a)) :=
    funext fun a => (v.fiberCoordinates_eq h s valid _ p rfl w z).trans (congrArg _ (eval_log X x a))
  rw [e]
  exact (IsBC.of_linearEquiv f).comp (bundle.bc x E.degree)

public lemma fiberCoordinates_basis {b : Basis n A (LH X E.degree)} (hb : v.Shows C T b)
    (s : l →+* ℂ) (x : A →+* l) (a) :
    v.fiberCoordinates C h s x (restrictClass X a) = x ∘ b.equivFun a := by
  have bc := v.fiberCoordinates_isBC valid h bundle s x
  have e : bc.basis b = Pi.basisFun l n := by
    ext j : 1
    rw [IsBC.basis_apply, Pi.basisFun_apply]
    exact (v.shows_iff h valid).mp hb s x j
  have := coords bc b a
  rwa [e, Pi.basisFun_equivFun, LinearEquiv.refl_apply] at this

variable [Algebra k A] [Algebra.Smooth k A] (σ : k →+* ℂ)
include σ

-- The representing map is an isomorphism since it is one on every field fiber.
lemma exists_shows (wide : Wide σ)
    (cont : ∀ a, Continuous (fun x : Sol σ A =>
      v.fiberCoordinates C h (.id ℂ) x.toRingHom (restrictClass X a))) :
    ∃ b, v.Shows C T b := by
  have := IsRegularRing.of_smooth k A
  let d (a) (j) : SpecializationFamily A := {
    get s x := v.fiberCoordinates C h s x (restrictClass X a) j
    natural s t _ _ u e := congrFun (v.fiberCoordinates_map h s valid _ t u e) j }
  choose R hR using fun a j => (d a j).regular wide
    ((continuous_apply j).comp (cont a))
  have eq {l : Type} [Field l] (s : l →+* ℂ) (x : A →+* l) (a) :
      x ∘ R a = v.fiberCoordinates C h s x (restrictClass X a) :=
    funext fun j => (hR a j s x).symm
  have bc {l : Type} [Field l] (s : l →+* ℂ) (x : A →+* l) :
      IsBC x (fun a => x ∘ R a) := by
    rw [funext (eq s x)]
    exact v.fiberCoordinates_isBC valid h bundle s x
  let f : LH X E.degree →ₗ[A] (n → A) := {
    toFun := R
    map_add' a b := by
      ext j
      refine detect σ (fun x => ?_)
      rw [Pi.add_apply, map_add]
      exact congrFun (map_add (bc (.id ℂ) x.toRingHom).linearMap a b) j
    map_smul' a b := by
      ext j
      refine detect σ (fun x => ?_)
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
      exact congrFun ((bc (.id ℂ) x.toRingHom).map_smul a b) j }
  have := bundle.finite E.degree
  let g := LinearEquiv.ofBijective f (test_bijective σ f bc)
  let b := Basis.ofEquivFun g
  refine ⟨b, (v.shows_iff h valid).mpr (fun s x j => ?_)⟩
  rw [← eq]
  change x ∘ b.equivFun (b j) = _
  ext i
  simp [Finsupp.single_apply, apply_ite x, Pi.single_apply, @eq_comm _ i j]

variable {b : Basis n A (LH X E.degree)} (hb : v.Shows C T b)
include hb h

lemma unique_shows (c) (hc : v.Shows C T c) :
    c = b := by
  ext j
  apply b.equivFun.injective
  exact funext (fun i => detect σ (fun x =>
    congrFun (show x.toRingHom ∘ b.equivFun (c j) = x.toRingHom ∘ b.equivFun (b j) by
      rw [← v.fiberCoordinates_basis valid h bundle hb (.id ℂ), ← v.fiberCoordinates_basis valid h bundle hb (.id ℂ),
        (v.shows_iff h valid).mp hb, (v.shows_iff h valid).mp hc]) i))

-- Test naturality on each fiber using the square induced on the interiors.
lemma natural_shows {Y : Cell (SNC A)} (R : Augmentation E q (inside Y))
    (f : X ⟶ Y)
    (hf : R.a.lcomp (Cell.mapMap (SnPair.openF _) f) = T.a)
    (c) (hc : v.Shows C R c) (j : n) :
    (pull (Geo.Log A) f).H E.degree (c j) = b j := by
  let g := Cell.mapMap (SnPair.openF _) f
  apply b.equivFun.injective
  refine funext (fun i => detect σ (fun x => ?_))
  let t := x.toRingHom
  change (t ∘ _) i = (t ∘ _) i
  rw [← v.fiberCoordinates_basis valid h bundle hb (.id ℂ), ← v.fiberCoordinates_basis valid h bundle hb (.id ℂ)]
  let p := P.pointOver (t.comp v.r)
  let w := E.fiber (P.f.pt (Sp.pt (t.comp v.r)))
  let z := Fiber.std (inside X) t
  let z' := Fiber.std (inside Y) t
  have square : z.map z' g ≫ R.leg (v.at_pin p rfl) w z' =
      T.leg (v.at_pin p rfl) w z := by
    apply w.cart.hom_ext_vert
    rw [show bareMap (_ ≫ _) = bareMap _ ≫ bareMap _ from
          mapMap_comp _ (z.map z' g) (R.leg (v.at_pin p rfl) w z'),
      Category.assoc, R.leg_base, T.leg_base,
      ← Category.assoc, (z.comm z' g).base,
      Category.assoc, ← hf, Along.lcomp_base]
  have e : pullN E.degree g (restrictClass Y (c j)) =
      restrictClass X ((pull (Geo.Log A) f).H E.degree (c j)) :=
    Cx.square_H_apply (Cell.cohAlong_naturality _ (Geo.LogOpen A) f) _
  rw [v.fiberCoordinates_eq h _ valid _ p rfl w z, v.fiberCoordinates_eq h _ valid _ p rfl w z,
    ← e, ← Fiber.pullD_map_evalN z z', ← hb (.id ℂ) p rfl w, ← hc (.id ℂ) p rfl w,
    ← pullD_comp_apply, square]

lemma transition_shows (g : P.Hom Q) {D : DeRhamChart E Q} {V : Q.Frame n} {G : GL n P.A}
    (e : DeRhamChart.Transition g U V C D G)
    (c) (hc : (v.through g).Shows D T c) :
    b.toMatrix c = G.val.map v.r := by
  ext i j
  refine detect σ (fun x => ?_)
  let t := x.toRingHom
  let s := RingHom.id ℂ
  let p := P.pointOver (t.comp v.r)
  let w := E.fiber (P.f.pt (Sp.pt (t.comp v.r)))
  let z := Fiber.std (inside X) t
  change (t ∘ b.equivFun (c j)) i = (G.val.map p.hom) i j
  rw [← v.fiberCoordinates_basis valid h bundle hb s, v.fiberCoordinates_eq h _ valid _ p rfl w z,
    ← hc s (g.mapPointOver p) rfl w z, ← e.basis s p w]
  unfold fiberClass
  rw [Basis.equivFun_apply, Basis.map_repr]
  exact congrArg (fun y => (C.basis s p w).repr y i)
    ((LinearEquiv.ofBijective _ (h s (v.at_pin p rfl) w z)).symm_apply_apply _)

variable [OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed]

lemma filtration_shows (d : ℤ) :
    LogForms.RealizesFiltration X b d ((C.F d).map v.r) := by
  let M := (C.F d).map v.r
  have idem : IsIdempotentElem M := (valid.idem d).map (v.r.mapMatrix)
  have proj a : M.mulVecLin (LinearMap.id (R := A) (M.mulVecLin a)) = M.mulVecLin a := by
    rw [LinearMap.id_apply, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, idem.eq]
  obtain ⟨g, hg⟩ := bundle.split d E.degree
  let g' := g ∘ₗ b.equivFun.symm.toLinearMap
  have proj' a : columns X b d (g' (columns X b d a)) = columns X b d a := by
    refine congrArg (columns X b d) ?_
    change g (b.equivFun.symm (b.equivFun _)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hg a
  rw [reads_iff]
  ext a
  rw [test_range σ _ g' proj', test_range σ _ _ proj]
  refine forall_congr' (fun x => ?_)
  let t := x.toRingHom
  let u := bundle.bc t E.degree
  rw [span_matrix, span_range _ (columns (outer X t) (u.basis b) d)
    (bundle.filtered t d E.degree) _ (fun r =>
      (congrArg _ (bundle.square t d E.degree r).symm).trans (coords u b _))]
  let p := P.pointOver (t.comp v.r)
  let w := E.fiber (P.f.pt (Sp.pt (t.comp v.r)))
  let z := fiber X t
  let r := Frames.ofD (.id ℂ) (C.basis (.id ℂ) p w)
  rw [← fiber_range _ _ _ (h (.id ℂ) (v.at_pin p rfl) w z).injective _ r
    (fun j => by
      rw [IsBC.basis_apply]
      exact (hb (.id ℂ) p rfl w z j).trans (eval_log X t _))]
  have flag : (r.arch ⊤).FdR id d = (M.map t).mulVecLin.range :=
    valid.flags (.id ℂ) p w r rfl d
  rw [r.arch_FdR, Groups.vecSpan_id] at flag
  rw [flag]

omit hb

public theorem computesFiltration_of_continuous (wide : Wide σ)
    (cont : ∀ a, Continuous (fun x : Sol σ A =>
      v.fiberCoordinates C h (.id ℂ) x.toRingHom (restrictClass X a))) :
    ComputesFiltration T bundle v C U where
  frame := by
    obtain ⟨b,hb⟩ := v.exists_shows valid h bundle σ wide cont
    exact ⟨b, hb, v.unique_shows valid h bundle σ hb⟩
  filtration _ hb := v.filtration_shows valid h bundle σ hb
  bc t := ⟨h.along (fiber X t), fun _ => v.shows_bc bundle t⟩
  natural R f hf _ c hb hc := v.natural_shows valid h bundle σ hb R f hf c hc
  transition g _ _ _ e _ c hb hc := v.transition_shows valid h bundle σ hb g e c hc

end ChartFactorization
end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
