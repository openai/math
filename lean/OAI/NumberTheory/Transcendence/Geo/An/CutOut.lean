module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.Geo.An.GeometrySpec
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Equations, tangents, and algebraization

For a projectively embedded family over an affine base: if on a central
fiber we cut out a parametrization in the sense of the smooth Chow theorem,
then the parametrization maps onto the fiber **and its algebraic tangents**.
Consequently a compatible deformation gives actual algebraization, smooth
over a smooth base.

* `PSpace.Embedded` : projective scheme with closed embedding
* `Embedded.Captures` : matching points and equations of given degree
* `Captures.family` : relative theorem
* Also deducing the single-fiber `AlgebraizeEmbedding` assembly node
  from `SmoothChow` and `ParamSmooth`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence.Analytic Filter Topology

namespace AlgebraicGeometry.PSpace

/-- Embedded projective scheme. -/
structure Embedded (S : Scheme.{0}) (ι : Type) where
  X : Scheme.{0}
  π : X ⟶ S
  j : X ⟶ PSpace ι
  closed : IsClosedImmersion (prod.lift π j)

namespace Embedded
attribute [instance] closed

variable {S : Scheme.{0}} {ι R : Type} [CommRing R] (Z : Embedded S ι)

section
variable [Finite ι]

instance : IsProjective Z.π := ⟨ι, ‹_›, Z.j, Z.closed⟩
instance : IsProper Z.π := IsProjective.isProper _
instance : IsSFT Z.π where

abbrev sft : SFT S := ⟨Z.X, Z.π⟩

end

def incl {s : S.pt R} (x : Z.π.fiberPt s) : (PSpace ι).pt R := Z.j.pt x.1

lemma pt_ext {x y : Z.X.pt R} (e : Z.π.pt x = Z.π.pt y) (h : Z.j.pt x = Z.j.pt y) : x = y := by
  refine (prod.lift Z.π Z.j).pt_injective (Scheme.pt.ext ?_)
  change x.hom ≫ prod.lift Z.π Z.j = y.hom ≫ prod.lift Z.π Z.j
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prod.lift_fst]
    exact congrArg Scheme.pt.hom e
  · rw [Category.assoc, Category.assoc, prod.lift_snd]
    exact congrArg Scheme.pt.hom h

lemma injective_incl (s : S.pt R) : Function.Injective (Z.incl (s := s)) :=
  fun x y h => Subtype.ext (Z.pt_ext (x.2.trans y.2.symm) h)

def image (s : S.pt R) : Set ((PSpace ι).pt R) := Set.range (Z.incl (s := s))

lemma mem_image_iff {s : S.pt R} {p} :
    p ∈ Z.image s ↔ ∃ x, Z.π.pt x = s ∧ Z.j.pt x = p :=
  ⟨fun ⟨x,e⟩ => ⟨x.1,x.2,e⟩, fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

open Scheme

theorem isEmbedding : Topology.IsEmbedding (fun z : Z.X.pt ℂ => (Z.π.pt z, Z.j.pt z)) := by
  let e := pt.prodHomeomorph S (PSpace ι)
  have eq : e ∘ (prod.lift Z.π Z.j).pt =
      (fun z => (Z.π.pt z, Z.j.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← eq]
  exact e.isEmbedding.comp (prod.lift Z.π Z.j).isEmbedding_pt

section
variable {M : Type} [TopologicalSpace M] [Plots M] {m : M}

lemma holAt_iff {u : M → Z.X.pt ℂ} :
    HolAt u m ↔ HolAt (fun z => Z.π.pt (u z)) m ∧ HolAt (fun z => Z.j.pt (u z)) m := by
  rw [← (prod.lift Z.π Z.j).regAt_pt_comp_iff, pt.regAt_prod_iff]
  simp only [← pt.pt_comp, prod.lift_fst, prod.lift_snd]

lemma holAt_fiber_iff {s : S.pt ℂ} {u : M → Z.π.An s} :
    HolAt u m ↔ HolAt (Z.incl ∘ u) m := by
  rw [regAt_subtype, Z.holAt_iff]
  have h : HolAt (fun z => Z.π.pt (u z).1) m :=
    (regAt_const (c := s)).congr (.of_forall fun z => (u z).2.symm)
  exact and_iff_right h

lemma hol_incl {s : S.pt ℂ} (x : Z.π.An s) : HolAt Z.incl x :=
  (Z.j.regAt_pt _).comp regAt_subtype_val

end

section
variable {T : Scheme.{0}} [Finite ι]

lemma exists_baseChange (f : T ⟶ S) :
    ∃ (W : Embedded T ι) (a : SFT.Cart f W.sft Z.sft), W.j = a.hom ≫ Z.j :=
  ⟨⟨_, _, _, MorphismProperty.of_isPullback
    (isPullback_prodLift_of_isPullback (.of_hasPullback Z.π f) Z.j) Z.closed⟩,
   ⟨_, .of_hasPullback ..⟩, rfl⟩

variable {Z}

lemma image_baseChange {f : T ⟶ S} {W : Embedded T ι}
    (a : SFT.Cart f W.sft Z.sft) (e : W.j = a.hom ≫ Z.j)
    (t : T.pt R) : W.image t = Z.image (f.pt t) := by
  have : (W.incl (s := t)) = Z.incl ∘ a.pt :=
    funext fun x => by rw [incl, e, pt.pt_comp]; rfl
  rw [image, this, Set.range_comp, a.pt_bijective.2.range_eq, Set.image_univ, image]

end

open MvPolynomial

/-- `Z` is cut out by these equations. -/
def Equations (Z : Embedded (Sp R) ι) {I : Sort*} (p : I → MvPolynomial ι R) : Prop :=
  ∀ {A : Type} [CommRing A] (s : (Sp R).pt A) {y v}, Rep y v →
    (y ∈ Z.image s ↔ ∀ i, eval₂ s.toRingHom v (p i) = 0)

lemma exists_equations {I : Sort*} (p : I → MvPolynomial ι R)
    (hp : ∀ i, ∃ d, (p i).IsHomogeneous d) :
    ∃ Z, Equations Z p := by
  let g := (zeroIdeal p hp).subschemeι
  let Z : Embedded (Sp R) ι := ⟨_, g ≫ prod.fst, g ≫ prod.snd, by
    rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    infer_instance⟩
  refine ⟨Z, ?_⟩
  intro A _ s y v hrep
  let x : (Sp R ⨯ PSpace ι).pt A := ⟨prod.lift s.hom y.hom⟩
  have e : Scheme.Hom.pt prod.fst x = s := pt.ext (prod.lift_fst ..)
  have e' : Scheme.Hom.pt prod.snd x = y := pt.ext (prod.lift_snd ..)
  rw [← e'] at hrep
  rw [Z.mem_image_iff]
  refine Iff.trans ?_ ((hrep.mem_range_zeroIdeal_iff p hp).trans (by rw [e]; rfl))
  rw [Set.mem_range]
  refine exists_congr fun z => ?_
  change ((g ≫ prod.fst).pt z = s ∧ (g ≫ prod.snd).pt z = y) ↔ g.pt z = x
  rw [pt.pt_comp, pt.pt_comp]
  exact ⟨fun ⟨a,b⟩ => pt.ext (prod.hom_ext
      (congrArg pt.hom (a.trans e.symm)) (congrArg pt.hom (b.trans e'.symm))),
    fun h => by rw [h]; exact ⟨e,e'⟩⟩

end Embedded
end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.Analytic
open AlgebraicGeometry PSpace
open scoped DualNumber

/-- Value-and-derivative at `x` as a dual number. -/
def HasDual (f : ℂ → ℂ) (d : ℂ[ε]) (x : ℂ) : Prop :=
  f x = d.fst ∧ HasDerivAt f d.snd x

namespace HasDual
variable {f g : ℂ → ℂ} {a b : ℂ[ε]} {x : ℂ}

lemma congr (h : HasDual f a x) (e : f =ᶠ[𝓝 x] g) : HasDual g a x :=
  ⟨e.self_of_nhds.symm.trans h.1, h.2.congr_of_eventuallyEq e.symm⟩

lemma unique (h : HasDual f a x) (k : HasDual f b x) : a = b :=
  TrivSqZeroExt.ext (h.1.symm.trans k.1) (h.2.unique k.2)

lemma add (h : HasDual f a x) (k : HasDual g b x) : HasDual (fun t => f t + g t) (a+b) x :=
  ⟨congrArg₂ _ h.1 k.1, h.2.add k.2⟩

lemma mul (h : HasDual f a x) (k : HasDual g b x) : HasDual (fun t => f t * g t) (a*b) x := by
  refine ⟨congrArg₂ _ h.1 k.1, ?_⟩
  simpa [h.1, k.1, add_comm] using! h.2.mul k.2

lemma const (x c : ℂ) : HasDual (fun _ => c) (algebraMap ℂ _ c) x :=
  ⟨rfl, hasDerivAt_const ..⟩

lemma line (d : ℂ[ε]) : HasDual (fun t => d.fst + t * d.snd) d 0 :=
  ⟨by simp, by simpa using! ((hasDerivAt_id' (0:ℂ)).mul_const d.snd).const_add d.fst⟩

open MvPolynomial

lemma eval {ι : Type*} {f : ℂ → ι → ℂ} {d}
    (h : ∀ i, HasDual (fun t => f t i) (d i) x) (p : MvPolynomial ι ℂ) :
    HasDual (fun t => p.eval (f t)) (aeval d p) x := by
  induction p using MvPolynomial.induction_on with
  | C => simpa only [eval_C, aeval_C] using const x _
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul, eval_X, aeval_X] using hp.mul (h i)

end HasDual

section
variable {S Z : Scheme.{0}} {ι : Type} {π : Z ⟶ S} {s : S.pt ℂ} {x : π.An s}

lemma hasDual_eval {c : ℂ → π.An s} (hc : HolAt c 0) (hx : c 0 = x)
    {f : Z.Raw} (hf : Z.RegAt x.1.support f) :
    HasDual (fun t => (c t).1.eval f)
      ((π.tgToTangent x (holVelocity' c hx)).dualPt.eval f) 0 := by
  subst x
  rw [Scheme.Hom.Tangent.eval_dualPt, π.tgToTangent_raw _ hf,
    holVelocity'_eval hc _ (π.regAt_eval hf)]
  exact ⟨rfl, ((π.regAt_eval hf).comp hc).analyticAt.differentiableAt.hasDerivAt⟩

/-- Given a germ of a curve and representative of its homogeneous coordinates,
value+differential in the dual numbers represents the dual point of
its velocity. -/
lemma rep_dualPt_velocity (j : Z ⟶ PSpace ι)
    {c : ℂ → π.An s} (hc : HolAt c 0) (hx : c 0 = x)
    {u : ℂ → ι → ℂ} {d : ι → ℂ[ε]}
    (hu : ∀ᶠ t in 𝓝 0, Rep (j.pt (c t).1) (u t))
    (hd : ∀ i, HasDual (fun t => u t i) (d i) 0) :
    Rep (j.pt (π.tgToTangent x (holVelocity' c hx)).dualPt) d := by
  let v := π.tgToTangent x (holVelocity' c hx)
  obtain ⟨i,hi⟩ := exists_inChart (j.pt v.dualPt)
  have h0 := hi.map (DualNumber.red ℂ)
  rw [← Scheme.pt.pt_map, v.map_red_dualPt] at h0
  have hne : IsUnit (d i).fst := by
    rw [← (hd i).1, ← hu.self_of_nhds.inChart_iff, hx]
    exact h0
  refine hi.rep_iff.mpr ⟨TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hne, fun k => ?_⟩
  let f := (PSpace ι).rawOf _ (ratio i k)
  have hf : Z.RegAt x.1.support (j.rawMap f) :=
    Scheme.RegAt.map j _ ((PSpace ι).regOn_rawOf _ _ _ (inChart_iff.mp h0))
  rw [hi.normVec_eq_eval, Scheme.pt.eval_pt]
  refine HasDual.unique (((hd i).mul (hasDual_eval hc hx hf)).congr ?_) (hd k)
  filter_upwards [hu, (hd i).2.continuousAt.eventually_ne ((hd i).1.symm ▸ hne.ne_zero)] with t ht hne
  rw [← Scheme.pt.eval_pt]
  have hi := ht.inChart_iff.mpr hne.isUnit
  simpa only [hi.normVec_eq_eval] using ht.mul_normVec hi k

end
end OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.PSpace.Embedded

variable {S : Scheme.{0}} {M ι : Type}

open MvPolynomial
open scoped DualNumber

/-- The parametrization lands in the fiber, and degree `D` equations of
the parametrization hold on the fiber. -/
structure Captures (Z : Embedded S ι) (s : S.pt ℂ) (f : M → CP ι) (D : ℕ) : Prop where
  mem : ∀ x, f x ∈ Z.image s
  vanishes {A : Type} [CommRing A] [Algebra ℂ A] {y v} :
    y ∈ Z.image (s.map (algebraMap ℂ A)) → Rep y v →
    ∀ p : MvPolynomial ι ℂ, p.IsHomogeneous D → CP.Vanishes f p → aeval v p = 0

section
variable {R : Type} [CommRing R] {Z : Embedded (Sp R) ι}
variable {I : Sort*} {p : I → MvPolynomial ι R}
variable {s : (Sp R).pt ℂ} {f : M → CP ι} {D : ℕ}

lemma Equations.captures (h : Z.Equations p)
    (hmem : ∀ x, f x ∈ Z.image s)
    (hspan : ∀ q : MvPolynomial ι ℂ, q.IsHomogeneous D → CP.Vanishes f q →
      q ∈ Submodule.span ℂ (Set.range fun i => (p i).map s.toRingHom)) :
    Z.Captures s f D where
  mem := hmem
  vanishes {A} _ _ _ v hy hr q hd hv := by
    suffices Submodule.span ℂ (Set.range fun i => (p i).map s.toRingHom) ≤
        LinearMap.ker (aeval v).toLinearMap from this (hspan q hd hv)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change eval₂ _ _ ((p i).map _) = 0
    rw [eval₂_map, ← Sp.toRingHom_map]
    exact (h _ hr).mp hy i

lemma Equations.mem (h : Z.Equations p)
    (hv : ∀ i, CP.Vanishes f ((p i).map s.toRingHom))
    (x : M) : f x ∈ Z.image s := by
  obtain ⟨v,hr⟩ := exists_rep (f x)
  exact (h s hr).mpr fun i => by rw [← eval_map]; exact hv i x v hr

end

variable {Z : Embedded S ι} {s : S.pt ℂ} {f : M → CP ι} {D : ℕ}

lemma Captures.range (h : Z.Captures s f D) (hc : CP.Cuts f D) :
    Set.range f = Z.image s := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr h.mem) (fun y hy => ?_)
  obtain ⟨v,hr⟩ := exists_rep y
  refine hc y v hr fun p hd hv => ?_
  exact h.vanishes (by simpa) hr p hd hv

lemma surjective_of_range (hr : Set.range f = Z.image s)
    {φ : M → Z.π.An s} (e : ∀ x, Z.incl (φ x) = f x) :
    Function.Surjective φ := by
  intro y
  obtain ⟨x,hx⟩ : Z.incl y ∈ Set.range f := hr.symm ▸ Set.mem_range_self y
  exact ⟨x, Z.injective_incl _ ((e x).trans hx)⟩

variable [TopologicalSpace M] [Plots M]

/-- The parametrization hits all algebraic vertical tangents. In fact, each such
tangent gives coordinates in dual numbers solving degree D equations, thus
is realized by a curve in the parameter manifold. -/
lemma Captures.surjective (h : Z.Captures s f D) (ht : CP.CutsTangent f D)
    {φ : M → Z.π.An s} (e : ∀ x, Z.incl (φ x) = f x) {x : M} (hf : HolAt f x) :
    Function.Surjective (Z.π.tgToTangent (φ x) ∘ dHol φ x) := by
  have hφ : HolAt φ x := Z.holAt_fiber_iff.mpr (by simpa [Function.comp_def, e])
  intro w
  obtain ⟨d,hr⟩ := exists_rep (Z.j.pt w.dualPt)
  have hv := hr.map (DualNumber.red ℂ)
  rw [← Scheme.pt.pt_map, w.map_red_dualPt] at hv
  rw [← show f x = Z.j.pt (φ x).1 from (e x).symm] at hv
  have aux (p : MvPolynomial ι ℂ) (hd : p.IsHomogeneous D) (hp : CP.Vanishes f p) :
      aeval d p = 0 := by
    refine h.vanishes (Z.mem_image_iff.mpr ⟨_, ?_, rfl⟩) hr p hd hp
    rw [w.pt_dualPt, (φ x).2]
  let v i := (d i).fst
  let w' i := (d i).snd
  have line : ∀ i, HasDual (fun t => (v + t • w') i) (d i) 0 :=
    fun i => HasDual.line _
  obtain ⟨c,u,hc,-,hc0,hu0,hu,hd⟩ := ht x v hv w' fun p hd hp => by
    have := (HasDual.eval line p).2
    rw [aux p hd hp] at this
    exact this
  subst x
  refine ⟨holVelocity c 0, ?_⟩
  rw [Function.comp_apply, dHol_holVelocity hφ hc]
  apply Scheme.Hom.Tangent.dualPt_injective
  refine Z.pt_ext ?_ (Rep.unique ?_ hr)
  · rw [Scheme.Hom.Tangent.pt_dualPt, w.pt_dualPt]
  · exact rep_dualPt_velocity Z.j (hφ.comp hc) rfl
      (hu.mono fun t ht => show Rep (Z.incl _) _ from (e (c t)).symm ▸ ht)
      (fun i => ⟨congrFun hu0 i, hd i⟩)

end AlgebraicGeometry.PSpace.Embedded

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y B : Scheme.{0}}
variable {M : Type} [TopologicalSpace M] [Plots M] {m : M}

open Function

section
variable {f : X ⟶ Y} {π : Y ⟶ B} {s : B.pt ℂ} {y : π.An s}

/-- For f : X → Y with Y smooth, given local parametrization F : Y × M → X,
if we hit all vertical tangents at a point we also hit the full tangent,
by a diagram chase. -/
private lemma split_lifting
    (hy : π.SmoothAt y.1.support)
    (φ : M → f.An y.1) (hφ : HolAt φ m)
    (hs : Function.Surjective (f.tgToTangent (φ m) ∘ dHol φ m))
    (F : π.An s × M → (f ≫ π).An s) (hF : HolAt F (y,m))
    (hsec : ∀ᶠ t in 𝓝 (y,m), f.pt (F t).1 = t.1.1)
    (he : ∀ᶠ z in 𝓝 m, (F (y,z)).1 = (φ z).1) :
    let x : (f ≫ π).An s := ⟨(φ m).1, by rw [pt.pt_comp, (φ m).2, y.2]⟩
    let D := ((f ≫ π).tgToTangent x).comp (dHol' F (Subtype.ext he.self_of_nhds))
    Function.Surjective D ∧
    Function.Surjective (f.relD (g := π) rfl (φ m).2) := by
  intro x D
  have vert (v : f.Tangent x.1) : ∃ u, D u = f.vertIncl π rfl x.1 v := by
    obtain ⟨w,rfl⟩ := hs v
    let l : M → π.An s × M := fun z => (y,z)
    have hl : HolAt l m := regAt_const.prodMk regAt_id
    refine ⟨dHol' l (show l m = (y,m) from rfl) w, Tangent.ext_regAt fun a ha => ?_⟩
    dsimp only [D, LinearMap.comp_apply, Function.comp_apply]
    rw [vertIncl_raw, tgToTangent_raw _ _ ha, tgToTangent_raw (x := φ m) _ _ ha,
      dHol'_dHol' hF hl]
    rw [dHol'_eval (f := fun t => F (l t)) (hF.comp hl) _ _ (regAt_eval ha),
      dHol_eval hφ _ (regAt_eval (x := φ m) ha)]
    exact w.eval_congr (he.mono fun _ e => congrArg (·.eval a) e)
  have ep : f.pt x.1 = y.1 := (φ m).2
  have hor : Function.Surjective (f.relD (g := π) rfl ep ∘ D) := by
    intro v
    obtain ⟨w,rfl⟩ := hy.bijective_tgToTangent.2 v
    let l := fun z : π.An s => (z,m)
    have hl : HolAt l y := regAt_id.prodMk regAt_const
    have e : (fun z => f.an (π' := π) rfl (F (l z))) =ᶠ[𝓝 y] id :=
      (hl.continuousAt.eventually hsec).mono fun _ h => Subtype.ext h
    refine ⟨dHol' l (show l y = (y,m) from rfl) w, ?_⟩
    dsimp only [Function.comp_apply, D, LinearMap.comp_apply]
    rw [← tgToTangent_dHol'_an, dHol'_dHol' (regAt_an ..) hF,
      dHol'_dHol' (g := fun t => f.an (π' := π) rfl (F t)) ((regAt_an ..).comp hF) hl,
      dHol'_congr e (e := e.self_of_nhds) (y := y) (e' := rfl)]
    exact congrArg _ (DFunLike.congr_fun (dHol_id y) w)
  refine ⟨fun v => ?_, Function.Surjective.of_comp hor⟩
  obtain ⟨u,hu⟩ := hor (f.relD rfl ep v)
  rw [Function.comp_apply] at hu
  obtain ⟨v',hv'⟩ := (exact_vertIncl_relD f π rfl ep (v - D u)).mp (by rw [map_sub, hu, sub_self])
  obtain ⟨u',hu'⟩ := vert v'
  exact ⟨u' + u, by rw [map_add, hu', hv', sub_add_cancel]⟩

end

lemma exists_geom_of_image {K : Type} [Field K] [IsAlgClosed K]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y.pt K) {U : Set X}
    (h : y.support ∈ f '' U) (hU : IsLocallyClosed U) :
    ∃ x : f.fiberPt y, x.1.support ∈ U := by
  obtain ⟨x,hx,he⟩ := h
  have : x ∈ Set.range (pullback.fst f y.hom) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨_,he.symm⟩
  obtain ⟨p,rfl⟩ := this
  obtain ⟨⟨q,hq⟩,hq'⟩ := (pullback.snd f y.hom).exists_geom_of_locallyClosed
    (Sp.pt (.id K)) ⟨p,hx⟩ (hU.preimage (pullback.fst f y.hom).continuous)
  refine ⟨⟨(pullback.fst f y.hom).pt q, ?_⟩, hq'⟩
  rw [← Scheme.pt.pt_comp, pullback.condition, Scheme.pt.pt_comp, hq]
  exact y.pt_hom_id

/-- Propagate a local condition from above a geometric point to a base
neighborhood, in a proper family. -/
lemma eventually_of_geom {K : Type} [Field K] [IsAlgClosed K]
    (f : X ⟶ Y) [IsProper f] (y : Y.pt K) {P : X → Prop}
    (h : ∀ x : f.fiberPt y, ∀ᶠ z in 𝓝 x.1.support, P z) :
    ∀ᶠ t in 𝓝 y.support, ∀ x, f x = t → P x := by
  let F := (interior {x | P x})ᶜ
  have hc : IsClosed F := isOpen_interior.isClosed_compl
  have : y.support ∈ (f '' F)ᶜ := by
    intro hy
    obtain ⟨x,hx⟩ := f.exists_geom_of_image y hy hc.isLocallyClosed
    exact hx (mem_interior_iff_mem_nhds.mpr (h x))
  filter_upwards [(f.isClosedMap _ hc).isOpen_compl.eventually_mem this] with _ hy x hx
  exact interior_subset (s := {x | P x}) (not_not.mp fun h => hy ⟨x,h,hx⟩)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

/-- Relative smoothness via analytic parametrization over a smooth base.
It suffices that at the given point of the special fiber we hit all vertical
tangents. -/
lemma smoothAt_param [ParamSmooth]
    {X Y : Scheme.{0}} {k : Type} [Field k] {f : X ⟶ Y} [LocallyOfFiniteType f]
    {π : Y ⟶ Sp k} [LocallyOfFiniteType π] {s : (Sp k).pt ℂ} {y : π.An s}
    {M : Type} [TopologicalSpace M] [Plots M] {m : M} {n : ℕ}
    (hy : π.SmoothAt y.1.support) (hm : HasDim m n)
    (φ : M → f.An y.1) (hφ : HolAt φ m)
    (hs : Function.Surjective (f.tgToTangent (φ m) ∘ dHol φ m))
    (F : π.An s × M → (f ≫ π).An s) (hF : HolAt F (y,m))
    (hsec : ∀ᶠ t in 𝓝 (y,m), f.pt (F t).1 = t.1.1)
    (he : ∀ᶠ z in 𝓝 m, (F (y,z)).1 = (φ z).1) :
    f.SmoothAt (φ m).1.support := by
  obtain ⟨h,h'⟩ := split_lifting hy φ hφ hs F hF hsec he
  let x : (f ≫ π).An s := ⟨(φ m).1, by rw [pt.pt_comp, (φ m).2, y.2]⟩
  have e : F (y,m) = x := Subtype.ext he.self_of_nhds
  have hx := ParamSmooth.smoothAt (hy.hasDim_an.prod hm) F hF e (fun v => h v)
  exact (smoothAt_iff_surjective_relD rfl (φ m).2 hx hy).mpr h'

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.PSpace.Embedded

variable {S : Scheme.{0}} {M ι : Type} [TopologicalSpace M] [Plots M]
variable {Z : Embedded S ι} {s : S.pt ℂ} {f : M → CP ι} {D : ℕ}

omit [TopologicalSpace M] [Plots M] in
lemma Captures.exists_lift (h : Z.Captures s f D) :
    ∃ φ : M → Z.π.An s, ∀ x, Z.incl (φ x) = f x :=
  Classical.axiomOfChoice h.mem

variable [CManifold M] {φ : M → Z.π.An s}

lemma Captures.iso (h : Z.Captures s f D) (ht : CP.CutsTangent f D)
    (e : ∀ x, Z.incl (φ x) = f x) {x : M} (hf : HolImmersionAt f x)
    (hs : Z.π.SmoothAt (φ x).1.support) : HolIsoAt φ x := by
  have eq : Z.incl ∘ φ = f := funext e
  have hφ := Z.holAt_fiber_iff.mpr (eq.symm ▸ hf.holAt)
  have hi := HolImmersionAt.of_comp (Z.hol_incl _) hφ (eq.symm ▸ hf)
  exact .of_bijective_dHol_of_hasDim (hasDim_cdim x) hs.hasDim_an hφ
    ⟨hi.injective_dHol,
      (Function.Surjective.of_comp_iff' hs.bijective_tgToTangent _).mp
        (h.surjective ht e hf.holAt)⟩

lemma Captures.equiv (h : Z.Captures s f D)
    (hc : CP.Cuts f D) (ht : CP.CutsTangent f D) (hf : HolEmbedding f)
    [Smooth Z.π] :
    ∃ e : M ≃ₜ Z.π.An s, (∀ x, HolAt e x) ∧ (∀ z, HolAt e.symm z) ∧
      ∀ x, Z.incl (e x) = f x := by
  obtain ⟨φ,e⟩ := h.exists_lift
  have iso (x) := h.iso ht e (hf.1 x) (Z.π.smoothAt _)
  have hb : Function.Bijective φ :=
    ⟨fun x y he => hf.2.injective (by rw [← e, ← e, he]),
      surjective_of_range (h.range hc) e⟩
  let g := Equiv.ofBijective φ hb
  have hs (y) : HolAt g.symm y := by
    obtain ⟨x,rfl⟩ := hb.2 y
    refine (iso x).regAt_comp_iff.mp ?_
    exact regAt_id.congr (.of_forall fun t => (g.symm_apply_apply t).symm)
  exact ⟨⟨g, continuous_iff_continuousAt.mpr fun x => (iso x).holAt.continuousAt,
           continuous_iff_continuousAt.mpr fun y => (hs y).continuousAt⟩,
         fun x => (iso x).holAt, hs, e⟩


variable {k : Type} [Field k] [ParamSmooth]

lemma Captures.smooth {Z : Embedded (Sp k) ι} [Finite ι] {s : (Sp k).pt ℂ}
    (h : Z.Captures s f D) (hc : CP.Cuts f D) (ht : CP.CutsTangent f D)
    (hf : ∀ x, HolAt f x) : Smooth Z.π := by
  obtain ⟨φ,e⟩ := h.exists_lift
  have hs := Z.π.eventually_of_geom s (P := Z.π.SmoothAt) (by
    intro y
    obtain ⟨x,rfl⟩ := surjective_of_range (h.range hc) e y
    have hp : HolAt φ x := Z.holAt_fiber_iff.mpr (by simpa [Function.comp_def,e] using hf x)
    exact (ParamSmooth.smoothAt (hasDim_cdim x) φ hp rfl
      (h.surjective ht e (hf x))).eventually)
  exact Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x => hs.self_of_nhds x (Subsingleton.elim ..)

variable [Finite ι]
variable {π : S ⟶ Sp k} [LocallyOfFiniteType π] {q : (Sp k).pt ℂ} {y : π.An q}

/-- Relative algebraization over a smooth base near a given fiber, in
pure dimension, assuming compatible deformation of the parametrization.
Concludes smoothness with the correct relative dimension over a Zariski
neighborhood. -/
lemma Captures.family (h : Z.Captures y.1 f D) {n : ℕ} (hd : PureDim M n)
    (hc : CP.Cuts f D) (ht : CP.CutsTangent f D) (hi : HolImmersion f)
    (hs : π.SmoothAt y.1.support)
    (F : π.An q × M → CP ι)
    (e : ∀ m, F (y,m) = f m)
    (hf : ∀ m, HolAt F (y,m))
    (hmem : ∀ m, ∀ᶠ t in 𝓝 (y,m), F t ∈ Z.image t.1.1) :
    ∀ᶠ s in 𝓝 y.1.support, ∀ z, Z.π z = s → Z.π.SmoothAt z ∧ Z.π.rdim z = n := by
  obtain ⟨φ,he⟩ := h.exists_lift
  refine Z.π.eventually_of_geom y.1 ?_
  rintro x
  obtain ⟨m,rfl⟩ := surjective_of_range (h.range hc) he x
  have hh (t : π.An q × M) (ht : F t ∈ Z.image t.1.1) :
      ∃ z : (Z.π ≫ π).An q, Z.π.pt z.1 = t.1.1 ∧ Z.j.pt z.1 = F t :=
    let ⟨x,hx⟩ := ht
    ⟨⟨x.1, by rw [Scheme.pt.pt_comp, x.2, t.1.2]⟩, x.2, hx⟩
  have : Nonempty ((Z.π ≫ π).An q) := (hh _ (hmem m).self_of_nhds).nonempty
  choose! g h1 h2 using hh
  have hφ := Z.holAt_fiber_iff.mpr (show HolAt (Z.incl ∘ φ) m from
    (hi m).holAt.congr (.of_forall fun _ => (he _).symm))
  have hg : HolAt g (y,m) :=
    regAt_subtype.mpr (Z.holAt_iff.mpr ⟨
      (regAt_subtype_val.comp regAt_fst).congr ((hmem m).mono fun _ ht => (h1 _ ht).symm),
      (hf m).congr ((hmem m).mono fun _ ht => (h2 _ ht).symm)⟩)
  have hz := Scheme.Hom.smoothAt_param hs (hd m) φ hφ
    (h.surjective ht he (hi m).holAt) g hg ((hmem m).mono h1) (.of_forall fun a =>
      Z.pt_ext ((h1 _ (hmem a).self_of_nhds).trans (φ a).2.symm)
        ((h2 _ (hmem a).self_of_nhds).trans ((e a).trans (he a).symm)))
  have iso := h.iso ht he (hi m) hz
  filter_upwards [hz.eventually, hz.eventually_rdim] with z h1 h2 using
    ⟨h1, h2.trans (hz.cdim_an.symm.trans (iso.hasDim_iff.mp (hd m)).cdim_eq)⟩

end AlgebraicGeometry.PSpace.Embedded

open AlgebraicGeometry PSpace

namespace OAI.NumberTheory.Transcendence.Analytic

theorem AlgebraizeEmbedding.assemblyStep [SmoothChow] [ParamSmooth] :
    AlgebraizeEmbedding where
  exists_scheme {k ι X} _ _ _ _ _ _ σ {f} hf h := by
    obtain ⟨D,hd,hc,ht,-⟩ := (h.and_eventually (SmoothChow.chow hf)).exists
    let I := {p : MvPolynomial ι k // p.IsHomogeneous D ∧ CP.Vanishes f (p.map σ)}
    obtain ⟨Z,hZ⟩ := Embedded.exists_equations (fun i : I => i.val) (fun i => ⟨_, i.property.1⟩)
    have hcap : Z.Captures (Sp.pt σ) f D := by
      apply hZ.captures
      · exact hZ.mem (fun i => by rw [Sp.toRingHom_pt]; exact i.property.2)
      · intro p hp hv
        refine Submodule.span_mono ?_ (hd p hp hv)
        rintro _ ⟨q,hq,hv,rfl⟩
        exact ⟨⟨q,hq,hv⟩, by simp⟩
    have := hcap.smooth hc ht (fun x => (hf.1 x).holAt)
    exact ⟨Z.X, Z.π, Z.j, Z.closed, this, hcap.equiv hc ht hf⟩

end OAI.NumberTheory.Transcendence.Analytic
