module

public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-! # Bundled analytic arrow of an SFT morphism -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y Z W : SFT S}

/-- The induced continuous map on analytic fibers. -/
@[implicit_reducible]
def Hom.an (f : X ⟶ Y) (s : S.pt ℂ) : C(X.pt s, Y.pt s) :=
  ⟨f.pt, f.hom.continuous_an f.over⟩

lemma Hom.an_apply (f : X ⟶ Y) (s : S.pt ℂ) (x : X.pt s) :
    f.an s x = f.pt x := rfl

@[simp] lemma id_an (X : SFT S) (s : S.pt ℂ) :
    Hom.an (𝟙 X) s = .id (X.pt s) :=
  ContinuousMap.ext pt_id

@[simp] lemma comp_an (f : X ⟶ Y) (g : Y ⟶ Z) (s : S.pt ℂ) :
    (f ≫ g).an s = (g.an s).comp (f.an s) :=
  ContinuousMap.ext (pt_comp f g)

lemma an_comm (s : S.pt ℂ) {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ W} {v : W ⟶ Z}
    (e : f ≫ g = u ≫ v) :
    (g.an s).comp (f.an s) = (v.an s).comp (u.an s) := by
  rw [← comp_an, ← comp_an, e]

end AlgebraicGeometry.SFT
