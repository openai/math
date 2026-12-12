module

public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
public import OAI.NumberTheory.Transcendence.Geo.An.Conj
import OAI.NumberTheory.Transcendence.Deep.Et.GenHomotopy

/-!
# Étale–Betti comparison and complex conjugation

On absolute or relative spaces of complex points, comparison maps
after conjugating are canonically related by a transformation of
geometric morphisms. The resulting maps on cohomology agree by the
prism homotopy for Godement.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.Arch

variable {S T X Y : Scheme.{0}}

def conjGen {x y : X.pt ℂ} (h : x.conj = y) :
    (EtSite X).Gen (toGeomPt x) (toGeomPt y) where
  on t := {
    hom := Sp.map conj ≫ t.hom
    fac := by
      rw [Category.assoc, t.fac]
      exact congrArg Scheme.pt.hom h
  }
  nat _ _ := OverPoint.Lift.ext (Category.assoc ..).symm

variable [EtaleAnFacts]

def conjVia {Z : Type} [TopologicalSpace Z] (f g : C(Z, X.pt ℂ))
    (h : ∀ z, (f z).conj = g z) :
    (via f).Trans (via g) where
  app z := conjGen (h z)
  good _ _ _ hs := Scheme.pt.continuous_conj.comp (via_good.mp hs)

def conjViaSquare {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (f : C(Z, X.pt ℂ)) (f' : C(W, Y.pt ℂ))
    (g : X ⟶ Y) (c : C(Z, W)) (h : ∀ z, (g.pt (f z)).conj = f' (c z)) :
    ((EtSite.map g).comp (via f)).Trans ((via f').comp (TopSite.map c)) :=
  (conjVia ⟨_, g.continuous_pt.comp f.continuous⟩ (f'.comp c) h).cast
    (via_post ..).symm (via_pre ..).symm

omit [EtaleAnFacts] in
lemma along_const {R S : Site} {f g : Geom S R} (τ : f.Trans g) (K : Cx) (i : ℤ) :
    (CxSh.Arrow.const f (.id K)).rg.H i = (CxSh.Arrow.const g (.id K)).rg.H i := by
  rw [← CxSh.Arrow.const_along _ τ]
  exact CxSh.Arrow.along_rg_H ..

variable {A : Type} [AddCommGroup A] {i : ℤ} {s : S.pt ℂ} {t : T.pt ℂ}

/-- Conjugation-compatible analogue of `relCompare_pull`, at cohomology level. -/
public lemma relCompare_pull_conj {π : X ⟶ S} {ρ : Y ⟶ T}
    (g : X ⟶ Y) (c : C(π.An s, ρ.An t))
    (h : ∀ x, (g.pt x.val).conj = (c x).val) :
    ((relCompare π s A).comp (Et.pull A g)).H i =
      (((Betti.sheafTheory A).map (TopCat.ofHom c).op).comp (relCompare ρ t A)).H i := by
  rw [relCompare_eq, Et.pull, ← CxSh.Arrow.rg_comp, relCompare_eq]
  have k := along_const
    (conjViaSquare ⟨_, continuous_subtype_val⟩ ⟨_, continuous_subtype_val⟩ g c h)
    (Cx.single 0 A) i
  exact k.trans (congrArg (fun f => Cx.Hom.H f i)
    (CxSh.Arrow.rg_comp (CxSh.Arrow.const (TopSite.map c) (.id (Cx.single 0 A)))
      (CxSh.Arrow.const (rel ρ t) (.id _))))

/-- Conjugation-compatible analogue of `EB_square`. -/
public lemma EB_square_conj [ZigComparison] (X : SFT S) (Y : SFT T)
    (g : X.X ⟶ Y.X) (c : C(X.pt s, Y.pt t))
    (h : ∀ x, (g.pt x.val).conj = (c x).val) (x) :
    EB X.π s A i ((Et.pull A g).H i x) =
      (Betti.pull A c).H i (EB Y.π t A i x) := by
  rw [EB_eq X, ← AddMonoidHom.comp_apply ((relCompare X.π s A).H i), ← Cx.Hom.comp_H,
    relCompare_pull_conj g c h, Cx.Hom.comp_H]
  exact (zig_EB Y t x).pull c

end OAI.NumberTheory.Transcendence.Arch
