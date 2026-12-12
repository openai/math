module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath

/-!
# Mapping étale paths with specified endpoints

Equalities between the images of the complex endpoints and chosen points
allow the mapped étale path to be written in the chosen endpoint types.
These maps preserve composition, analytic paths, and paths induced by
field embeddings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Paths

open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {x y z : X.pt ℂ} {a b c : Y.pt ℂ}
  (e : f.pt x = a) (d : f.pt y = b) (h : f.pt z = c)

abbrev ComplexEtalePath (x y : X.pt ℂ) := EtPath (Arch.toGeomPt x) (Arch.toGeomPt y)

include e d in
/-- Push an étale path forward and identify its endpoints with the chosen points. -/
def mapEtalePath (p : ComplexEtalePath x y) : ComplexEtalePath a b :=
  d ▸ e ▸ (EtSite.map f).sendPath p

lemma mapEtalePath_heq (p : ComplexEtalePath x y) :
    mapEtalePath f e d p ≍ (EtSite.map f).sendPath p := by
  subst a b; rfl

lemma mapEtalePath_trans (p : ComplexEtalePath x y) (q : ComplexEtalePath y z) :
    mapEtalePath f e h (p.trans q) = (mapEtalePath f e d p).trans (mapEtalePath f d h q) := by
  subst a b c; exact (EtSite.map f).sendPath_trans p q

lemma continuous_mapEtalePath : Continuous (mapEtalePath f e d) := by
  subst a b; exact (EtSite.map f).continuous_sendPath

lemma mapEtalePath_arch [EtaleAnFacts] {T : Type} [TopologicalSpace T] {x y : T}
    {g : C(T, X.pt ℂ)} {i : C(T, Y.pt ℂ)} (sq : ∀ z, f.pt (g z) = i z)
    (p : Curves.πpath x y) :
    mapEtalePath f (sq x) (sq y) (Arch.path g p) = Arch.path i p := by
  obtain rfl : (⟨_, f.continuous_pt.comp g.continuous⟩ : C(T, Y.pt ℂ)) = i :=
    ContinuousMap.ext sq
  exact Arch.sendPath_path g p f

lemma mapEtalePath_embedding (g : EtEmbedding (Arch.toGeomPt x) (Arch.toGeomPt y))
    (i : EtEmbedding (Arch.toGeomPt a) (Arch.toGeomPt b)) (eq : g.hom = i.hom) :
    mapEtalePath f e d g.path = i.path := by
  subst a b
  have h : g.push f = i := EtEmbedding.ext eq
  exact h ▸ g.sendPath_path f

end OAI.NumberTheory.Transcendence.Curves.Paths
