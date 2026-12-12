module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Local
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic

/-!
# Test cochains compute singular cohomology

For a good test space (`Test.Good`: metrizable locally contractible,
with simplices closed under rational affine pullbacks, local contractions
respecting test simplices), restriction from singular to test cochains
is a quasi-isomorphism. Indeed the map becomes a quasi-isomorphism locally
by the local contractions. The sheaf complexes on either side are flabby,
so we can work with global sections; these compute cochain cohomology
on either side by subdivision.

-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti.Test

variable {X Y : Test} {A : Type} [AddCommGroup A]

theorem boundedBelow_sheaf (X : Test) :
    (X.sheaf A).BoundedBelow :=
  ⟨0, fun _ => isGE_stalk⟩

theorem Good.flabby_sheaf (h : X.Good) :
    (X.sheaf A).Flabby :=
  letI := h.metrizable
  fun _ => flabby

theorem Local.qiso_stalkMap (hx : X.Local) (hy : Y.Local) (f : X ⟶ Y) (x : X) :
    (stalkMap A f x).Qiso := by
  refine (hy.qiso_sheafAug (f.map x)).cancel_right ?_
  rw [sheafAug_app, ← Cx.Hom.comp_assoc, stalkMap_germ]
  exact hx.qiso_sheafAug x

def inclGerm (X : Test) (A : Type) [AddCommGroup A] :
    ((all X).sheaf A).Hom (X.sheaf A) where
  app := stalkMap A (incl X)
  map i := by
    rw [← TopSite.pull_id (((all X).sheaf A).sheets i)]
    exact (move A (incl X)).map i

theorem inclGerm_toGlobal (X : Test) :
    (inclGerm X A).onGlobal.comp ((all X).toGlobal A) =
      (X.toGlobal A).comp (pull A (incl X)) :=
  Cx.Hom.ext fun _ c => CxSh.section_ext fun x _ => stalkMap_germ_apply (incl X) x c

theorem Good.qiso_incl (h : X.Good) :
    (pull A (incl X)).Qiso := by
  refine h.qiso_toGlobal.cancel_left ?_
  rw [← inclGerm_toGlobal]
  exact (h.all_of.flabby_sheaf.global_qiso h.flabby_sheaf
    (boundedBelow_sheaf _) (boundedBelow_sheaf _) (u := inclGerm X A)
    (h.local_test.qiso_stalkMap h.all_of.local_test (incl X))).comp h.all_of.qiso_toGlobal

end OAI.NumberTheory.Transcendence.Betti.Test
