module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint

/-!
# A finite trace

Integral pullback for a finite cover of a smooth connected variety:
its kernel is killed by a fixed positive integer, independent of
constant coefficient ring.

* An invariant functional on a generic stalk here extends to a map to
  constant sheaf by generization (use irreducible components of étale
  charts).
* The generic stalk of the pushforward has a canonical invariant sum
  via geometric lift formula: generic monodromy acts naturally in
  coefficients, even set maps, so just permutes indices.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleTrace

variable {X Y : Scheme.{0}} {k : Type} [Field k]

section Extension

variable (π : X ⟶ Sp k) [Smooth π] (p : X.GeomPt) (hp : ∀ x, x ≤ p.center)

def gen (hp : ∀ x, x ≤ p.center) (q : X.GeomPt) : (EtSite X).Gen q p :=
  ((Site.Gen.nonempty_et _ _).mpr (hp _)).some

/-- Lift of generic point to étale chart has generic center on its component. -/
lemma maximal (hp : ∀ x, x ≤ p.center) (U : X.EtChart) (u : p.Lift U.hom) :
    IsMax u.up.center := by
  intro y hy
  have h : y ⤳ u.up.center := hy
  have := lqf_unramified U.hom
  have e := (h.map U.hom.continuous).antisymm
    (by rw [u.apply_center_up]; exact hp _)
  exact (eq_of_specializes_lqf U.hom h e.eq).le

lemma transitive (U : X.EtChart) (u v : p.Lift U.hom) (h : v.up.center ⤳ u.up.center) :
    ∃ g : (EtSite X).Gen p p, g.on u = v := by
  obtain ⟨j⟩ := (Site.Gen.nonempty_et u.up v.up).mpr h
  refine ⟨j.send (EtSite.map U.hom) _ _ u.push_up v.push_up, ?_⟩
  rw [Site.Gen.on_eq]
  exact (Site.Gen.up_exists_iff _ u v).mp ⟨j,rfl⟩

include π in
lemma extend {A : (EtSite X).pt → Type*} (a : Sheets A)
    {B : Type*} (b : A p → B) (inv : ∀ (g : (EtSite X).Gen p p) x, b (g.act a x) = b x) :
    a.Map (Sheets.const _ _) (fun q x => b ((gen p hp q).act a x)) := by
  intro U s hs
  apply Sheets.locality
  intro q u
  let t : p.Lift (U : X.EtChart).hom := (gen p hp q).on u
  have hc := ((U : X.EtChart).hom ≫ π).isClopen_component_of_smooth
    (Scheme.component_iff.mpr ⟨_, maximal p hp U t, rfl⟩)
  let W : (U : X.EtChart).left.Opens := ⟨_,hc.isOpen⟩
  obtain ⟨v,hv⟩ := OverPoint.Lift.refine_open u W
    (specializes_iff_mem_closure.mp ((gen p hp q).specializes_on u))
  refine ⟨_, v, _, hv, (Sheets.global_const _ (b (s p t)) _).congr fun r w => ?_⟩
  dsimp
  rw [Site.Gen.act_good _ hs]
  have he : MorphismProperty.IsMultiplicative @Etale.{0} :=
    HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities
  have : MorphismProperty.IsStableUnderComposition @Etale.{0} := he.toIsStableUnderComposition
  let w' := OverPoint.Lift.res w (OverChart.joinHom U (Scheme.EtChart.of W.ι))
  have hw : w'.up.center ∈ W := (OverPoint.Lift.up w).center.property
  obtain ⟨g,hg⟩ := transitive p U ((gen p hp r).on w') t (specializes_iff_mem_closure.mpr
    (((gen p hp r).specializes_on w').mem_open hc.isOpen hw))
  rw [← hg, ← g.act_good hs, inv]

end Extension

variable (f : Y ⟶ X)

abbrev K (A : Cx.{0}) := (EtSite.map f).pushCx (CxSh.const _ A)

section Permutation

variable [EtIntegralBC.{0}] [IsFinite f] {A B : Cx.{0}}
  (p : X.GeomPt) (g : (EtSite X).Gen p p)

def E (t : p.Lift f) : ((K f A).stalk p) ⟶ₖ A :=
  EtSite.pushEval (CxSh.const _ A) t

lemma evals (i : ℤ) : Function.Bijective
    (fun x : ((K f A).stalk p).E i => fun t => (E f p t).f i x) :=
  EtIntegralBC.finite f (CxSh.const _ A) p i

lemma natural {i j : ℤ}
    (x : ((K f A).stalk p).E i) (y : ((K f B).stalk p).E j) (u : A.E i → B.E j)
    (h : ∀ t, (E f p t).f j y = u ((E f p t).f i x)) (t : p.Lift f) :
    (E f p t).f j ((g.actCx (K f B)).f j y) =
    u ((E f p t).f i ((g.actCx (K f A)).f i x)) := by
  let m : (Sheets.const (EtSite Y) _).Hom (Sheets.const _ _) := ⟨fun _ => u, Sheets.map_const _ _⟩
  let v : ((K f A).term i).sheets.Hom ((K f B).term j).sheets :=
    (EtSite.map f).pushHom m

  have aux (q : Y.GeomPt) {r} (e : (EtSite.map f) q = r) (z : ((K f A).stalk r).E i) :
      (((EtSite.map f).counitCx (CxSh.const _ B)).appAt e).f j (v r z) =
      u ((((EtSite.map f).counitCx (CxSh.const _ A)).appAt e).f i z) := by
    subst r
    exact (EtSite.map f).counit_pushHom m z
  obtain rfl : y = v p x := (evals f p j).1 (funext fun s => (h s).trans (aux _ s.push_up x).symm)
  have e : (g.actCx (K f B)).f j (v p x) = v p ((g.actCx (K f A)).f i x) := g.act_nat v x
  rw [e]
  exact aux _ t.push_up _

lemma permutes_aux [Finite (p.Lift f)] (A : Cx.{0}) (e : p.Lift f ≃ A.E 0) :
    ∃ σ : Equiv.Perm (p.Lift f), ∀ (B : Cx.{0}) i y t,
      (E f p t).f i ((g.actCx (K f B)).f i y) = (E f p (σ t)).f i y := by
  obtain ⟨x,hx⟩ := (evals (A := A) f p 0).2 e
  let σ (t : p.Lift f) := e.symm ((E f p t).f 0 ((g.actCx (K f A)).f 0 x))
  have key (B : Cx.{0}) i y t :
      (E f p t).f i ((g.actCx (K f B)).f i y) = (E f p (σ t)).f i y := by
    apply natural f p g x y (fun a => (E f p (e.symm a)).f i y) _ t
    intro s
    rw [show (E f p s).f 0 x = e s from congrFun hx s, e.symm_apply_apply]
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp ?_),key⟩
  intro t s h
  obtain ⟨y,hy⟩ : ∃ y, (g.actCx (K f A)).f 0 y = x :=
    ((g.isIso_iff_center.mpr rfl).act_bijective ((K f A).term 0).sheets).2 x
  apply e.injective
  rw [← hx]
  dsimp
  rw [← hy, key, key, h]

lemma permutes [Fintype (p.Lift f)] [Nonempty (p.Lift f)] :
    ∃ σ : Equiv.Perm (p.Lift f), ∀ (B : Cx.{0}) i y t,
      (E f p t).f i ((g.actCx (K f B)).f i y) = (E f p (σ t)).f i y := by
  let n := Fintype.card (p.Lift f)
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  apply permutes_aux f p g ⟨fun _ => AddCommGrpCat.of (ZMod n),fun _ => 0,fun _ _ _ => rfl⟩
  exact (Fintype.equivFin _).trans (ZMod.finEquiv n).toEquiv

end Permutation

section Trace

variable (π : X ⟶ Sp k) [Smooth π] (p : X.GeomPt)
  (hp : ∀ x, x ≤ p.center) [Fintype (p.Lift f)]
  (A : Cx.{0})

def tr : ((K f A).stalk p) ⟶ₖ A where
  f i := ∑ t, (E f p t).f i
  comm := by
    intro i j h x
    simp only [AddMonoidHom.finsetSum_apply, map_sum]
    exact Finset.sum_congr rfl (fun _ _ => Cx.Hom.comm ..)

abbrev u : (CxSh.const (EtSite X) A).Arrow (CxSh.const (EtSite Y) A) :=
  .const (EtSite.map f) (.id _)

def unit : (CxSh.const (EtSite X) A).Hom (K f A) :=
  (EtSite.map f).adjoint (u f A) rfl

omit [Fintype (p.Lift f)] [Smooth π] in
lemma unit_eval (t : p.Lift f) :
    (E f p t).comp ((unit f A).app p) = Cx.Hom.id _ := by
  suffices ∀ q : Y.GeomPt, ∀ r : X.GeomPt, ∀ e : (EtSite.map f) q = r,
      (((EtSite.map f).counitCx (CxSh.const _ A)).appAt e).comp
      ((unit f A).app r) = Cx.Hom.id _ from this _ _ t.push_up
  rintro q _ rfl
  exact congrArg (fun u => (u.app q : A ⟶ₖ A)) ((EtSite.map f).counit_adjoint (u f A) rfl)

variable [EtIntegralBC.{0}] [IsFinite f] [Nonempty (p.Lift f)]

def trace : (K f A).Hom (CxSh.const (EtSite X) A) where
  app q := (tr f p A).comp ((gen p hp q).actCx (K f A))
  map i := extend π p hp ((K f A).term i).sheets ((tr f p A).f i) <| by
    intro g x
    obtain ⟨σ,hσ⟩ := permutes f p g
    change (∑ t, (E f p t).f i) ((g.actCx (K f A)).f i x) = (∑ t, (E f p t).f i) x
    simp only [AddMonoidHom.finsetSum_apply, hσ]
    exact Equiv.sum_comp σ (fun t => (E f p t).f i x)

lemma trace_unit (R : Type) [Ring R] [A.Scalar R] :
    (trace f π p hp A).comp (unit f A) =
    (CxSh.const _ A).smulMap (Fintype.card (p.Lift f) : R) := by
  apply CxSh.Hom.ext
  intro q
  change (tr f p A).comp (((gen p hp q).actCx (K f A)).comp ((unit f A).app q)) =
    A.smulMap (Fintype.card (p.Lift f) : R)
  rw [Site.Gen.actCx_nat, Site.Gen.actCx_const]
  ext i x
  change (∑ t, (E f p t).f i) (((unit f A).app p).f i x) =
    (Fintype.card (p.Lift f) : R) • x
  have e (t) : (E f p t).f i (((unit f A).app p).f i x) = x :=
    congrArg (fun u => u.f i x) (unit_eval f p A t)
  rw [AddMonoidHom.finsetSum_apply, Nat.cast_smul_eq_nsmul]
  simp [e]

include π hp in
lemma kill (R : Type) [Ring R] [A.Scalar R]
    (hA : (CxSh.const (EtSite Y) A).BoundedBelow) (i : ℤ)
    (x : (CxSh.const (EtSite X) A).Rsections.H i)
    (hx : (u f A).rg.H i x = 0) :
    Fintype.card (p.Lift f) • x = 0 := by
  have hu : (unit f A).rg.H i x = 0 := by
    have e := (EtSite.map f).counit_adjoint (u f A) rfl
    have c := (EtSite.map f).counit_rg_qiso_of_pushToR hA (EtIntegralBC.pushToR f hA)
    apply (c i).1
    rw [← e, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow, Cx.Hom.comp_H] at hx
    rw [map_zero]
    exact hx
  rw [← Nat.cast_smul_eq_nsmul R, ← Cx.smulMap_H_apply, ← CxSh.rg_smulMap,
    ← trace_unit f π p hp A R, CxSh.Hom.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    hu, map_zero]

end Trace

public theorem finite_cover [EtIntegralBC.{0}] [IsFinite f] [Surjective f]
    (π : X ⟶ Sp k) [Smooth π] [ConnectedSpace X] :
    ∃ N : ℕ, 0 < N ∧
    ∀ (R : Type) [CommRing R] (i : ℤ) (x : Et.cohom R X i),
      (Et.pull R f).H i x = 0 → N • x = 0 := by
  have := π.isIntegral_of_smooth
  obtain ⟨p,hp⟩ := OverPoint.center_surjective (genericPoint X)
  let := IntegralProof.finite_lift (f := f) p
  let := Fintype.ofFinite (p.Lift f)
  have : Nonempty (p.Lift f) := by
    obtain ⟨q,h⟩ := f.ac_surjective p.pt
    exact ⟨⟨q.hom, congrArg (fun a => a.hom) h⟩⟩
  refine ⟨_, Fintype.card_pos (α := p.Lift f), fun R _ i x hx => ?_⟩
  exact kill f π p (fun a => hp ▸ genericPoint_specializes a) (Cx.single 0 R) R
    (Et.coeff_isGE _ _).boundedBelow i x hx

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleTrace
