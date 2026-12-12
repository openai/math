module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag
public import OAI.NumberTheory.Transcendence.Geo.Betti.Admission
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-!
# Compatibility of local integration

Criterion to compare a map defined on global cochains with the comparison
via Godement resolutions. The intended application is de Rham comparison
on complex manifolds and its compatibility with integration over smooth
simplices.

Suppose `A` is a complex of soft sheaves under the constants (`unit`),
and we're given a map `i` from global cochains of `A` to test cochains,
preserving constant cochains, satisfying a locality property: if the
input vanishes at a point, then all integrals vanish in a neighborhood.

Then we fill in the diagram:

```
           Γ(A) -----> RG(A) <---------- RG(const)
            |i           |                 |
            v            v                 v
         cochains ---> middle ========== middle
```

all naturally (strictly) in maps. We assume the test spaces are good.
If also the unit is a quasi-isomorphism and A bounded below then `i`
is a quasi-isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence

open Opposite
open Cx (NatX)

namespace Coeffs

variable {J : Type*} [Category* J] {S : Sites J} {A : Coeffs S} {B : Coeffs S}

/-- Criterion for localizing a map on global cochains. -/
structure LocalMap (m : NatX A.globalCx B.globalCx) : Prop where
  surjective (j : J) (p k) : Surjective (((A.obj j).gEval p).f k)
  ker (j : J) (p k s) :
    ((A.obj j).gEval p).f k s = 0 →
    ((B.obj j).gEval p).f k ((m.app (op j)).f k s) = 0

namespace LocalMap

variable {m : NatX A.globalCx B.globalCx} (h : LocalMap m)

def term (h : LocalMap m) (j : J) (p k) :
    ((A.obj j).stalk p).E k →+ ((B.obj j).stalk p).E k :=
  (((A.obj j).gEval p).f k).liftOfRightInverse _ (rightInverse_surjInv (h.surjective j p k))
    ⟨(((B.obj j).gEval p).f k).comp ((m.app (op j)).f k), h.ker j p k⟩

theorem term_eval (j : J) (p k s) :
    h.term j p k (((A.obj j).gEval p).f k s) =
    ((B.obj j).gEval p).f k ((m.app (op j)).f k s) := by
  unfold term
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

def app (h : LocalMap m) (j : J) : (A.obj j).Hom (B.obj j) where
  app p := {
    f := h.term j p
    comm e t := by
      obtain ⟨s, rfl⟩ := h.surjective j p _ t
      rw [term_eval, Cx.Hom.comm, Cx.Hom.comm, Cx.Hom.comm, term_eval]
      rfl
  }
  map k := by
    have hi := Sheets.map_from_const (a := (A.obj j).sheets k) CxSh.global_gEval
    refine hi.of_surjective (fun p => h.surjective j p k) (Sheets.map_from_const fun s => ?_)
    change ((B.obj j).sheets k).Global (fun p => h.term j p k _)
    simp_rw [term_eval]
    exact CxSh.global_gEval _

theorem eval_globalCx_map {i j : J} (f : i ⟶ j) (p k s) :
    (A.atPt f p).f k (((A.obj j).gEval ((S.map f) p)).f k s) =
    ((A.obj i).gEval p).f k ((A.globalCx.map f.op).f k s) := rfl

def desc (h : LocalMap m) : A.Hom B where
  app := h.app
  commute {i j} f p := by
    refine Cx.Hom.ext fun k t => ?_
    obtain ⟨s, rfl⟩ := h.surjective j _ k t
    change (B.atPt f p).f k (h.term j _ k _) = h.term i p k ((A.atPt f p).f k _)
    rw [term_eval, eval_globalCx_map, eval_globalCx_map, term_eval]
    exact congrArg (fun g => ((B.obj i).gEval p).f k (g.f k s)) (m.naturality f.op)

theorem desc_global : h.desc.global = m :=
  NatX.ext fun _ => Cx.Hom.ext fun _ s => CxSh.section_ext fun p _ => h.term_eval _ p _ s

end LocalMap

end Coeffs

namespace Betti.Test

variable {J : Type*} [Category* J] {F : J ⥤ Test}
  {R : Type} [AddCommGroup R] {A : Coeffs (sites.pre F)}

/-- Criteria for an integration map. -/
structure Integrator (u : ((constants R).pre F).Hom A)
    (i : NatX A.globalCx (F.op ⋙ cochains R)) : Prop where
  good (j) : (F.obj j).Good
  soft (j) : (A.obj j).Soft
  germ_zero (j x k s) : ((A.obj j).gEval x).f k s = 0 →
    ((F.obj j).germ x).f k ((i.app (op j)).f k s) = 0
  aug (j) :
    (((i.app (op j)).comp (u.app j).onGlobal).comp
      (coeffSection (TopSite (F.obj j)) (Cx.single 0 R))) =
      SS.augMap R (F.obj j).K

variable {u : ((constants R).pre F).Hom A}
  {i : NatX A.globalCx (F.op ⋙ cochains R)}

namespace Integrator

variable (h : Integrator u i)

include h in
theorem localMap : Coeffs.LocalMap (B := (coeffs R).pre F)
    (((globalNat R).whisker F.op).comp i) where
  surjective j := by
    let := (h.good j).metrizable
    exact CxSh.Soft.gEval_surjective (X := (F.obj j)) (h.soft j)
  ker := h.germ_zero

def germHom (h : Integrator u i) : A.Hom ((coeffs R).pre F) :=
  h.localMap.desc

theorem germHom_global :
    h.germHom.global = ((globalNat R).whisker F.op).comp i :=
  h.localMap.desc_global

theorem germHom_unit : h.germHom.comp u = (coeffsAug R).pre F :=
  Coeffs.Hom.ext fun j => CxSh.Hom.ext fun x => Cx.Hom.ext fun k a =>
    let g := (F.obj j).germ (A := R) x
    (h.localMap.term_eval j x k
      (((u.app j).onGlobal.comp (coeffSection _ (Cx.single 0 R))).f k a)).trans
    (congrArg (fun f => g.f k (f.f k a)) (h.aug j))

def bridge (h : Integrator u i) : NatX A.Rsections (F.op ⋙ middle R) :=
  h.germHom.rg

theorem left :
    h.bridge.comp A.intoRsections = ((toMiddle R).whisker F.op).comp i :=
  h.germHom.intoRsections.symm.trans
    (congrArg (((coeffs R).pre F).intoRsections.comp) h.germHom_global)

theorem right :
    h.bridge.comp u.rg = (constToMiddle R).whisker F.op :=
  ((h.germHom.rg_comp u).symm.trans (congrArg Coeffs.Hom.rg h.germHom_unit)).trans
    ((coeffsAug R).rg_pre F)

include h in
theorem germHom_qiso (j : J) (hj : (u.app j).Qiso) :
    (h.germHom.app j).Qiso := by
  intro x
  refine (hj x).cancel_right ?_
  change (((h.germHom.comp u).app j).app x).Qiso
  rw [h.germHom_unit]
  exact (h.good j).local_test.qiso_sheafAug x

include h in
theorem qiso (j : J) (hb : (A.obj j).BoundedBelow) (hj : (u.app j).Qiso) :
    (i.app (op j)).Qiso := by
  let := (h.good j).metrizable
  let := TopologicalSpace.metrizableSpaceMetric (F.obj j)
  have hg := CxSh.Soft.global_qiso (X := (F.obj j))
    (h.soft j) ((h.good j).flabby_sheaf.soft)
    hb (boundedBelow_sheaf _) (h.germHom_qiso j hj)
  change (h.germHom.global.app (op j)).Qiso at hg
  rw [h.germHom_global] at hg
  exact (h.good j).qiso_toGlobal.cancel_left hg

end Integrator

end Betti.Test
end OAI.NumberTheory.Transcendence
