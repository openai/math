module

public import OAI.NumberTheory.Transcendence.Geo.An.HolConj
public import OAI.NumberTheory.Transcendence.Geo.An.PlotFunctor
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf

/-!
# Complex conjugation on points of schemes

Antiholomorphic functoriality with respect to the base-field embedding.
-/

@[expose] public section

noncomputable section

open Filter Topology CategoryTheory OAI.NumberTheory.Transcendence Analytic HolRing

namespace AlgebraicGeometry

variable {X Y S T : Scheme.{0}} {s s' : S.pt ℂ} {t t' : T.pt ℂ}

namespace Scheme.pt

/-- Complex conjugation of a point. -/
def conj (x : X.pt ℂ) : X.pt ℂ := x.map (starRingEnd ℂ)

@[simp] theorem conj_conj (x : X.pt ℂ) : x.conj.conj = x := by
  simp [conj, map_map]

theorem conj_symm {x y : X.pt ℂ} (h : x.conj = y) : y.conj = x := h ▸ conj_conj x

@[simp] theorem pt_conj (f : X ⟶ Y) (x : X.pt ℂ) : f.pt x.conj = (f.pt x).conj := pt_map ..

@[simp] theorem support_conj (x : X.pt ℂ) : x.conj.support = x.support := support_map ..

@[simp] theorem eval_conj (x : X.pt ℂ) (r : X.Raw) :
    x.conj.eval r = starRingEnd ℂ (x.eval r) := eval_map ..

theorem antiAt_pt_conj (x : X.pt ℂ) : AntiAt conj x := by
  rw [antiAt_iff_down, regAt_iff]
  refine .of_forall fun z => ⟨?_, fun r hr => ?_⟩
  · simpa [Function.comp_def] using
      (continuous_support.comp Conjugate.continuous_down).continuousAt (x := z)
  simp only [Function.comp_apply, support_conj] at hr
  simp only [Function.comp_apply, eval_conj]
  exact (hr.holAt_eval.comp_anti antiAt_down).conj

@[fun_prop] theorem continuous_conj : Continuous (conj (X := X)) :=
  continuous_iff_continuousAt.mpr fun x => (antiAt_pt_conj x).continuousAt

end Scheme.pt

@[simp] theorem Sp.pt_conj {R : Type} [CommRing R] (σ : R →+* ℂ) :
    (Sp.pt σ).conj = Sp.pt ((starRingEnd ℂ).comp σ) := Sp.pt_map ..

namespace Scheme.Hom

/-- Conjugation on analytification. -/
def anConj (π : X ⟶ S) (h : s.conj = s') : π.An s ≃ₜ π.An s' where
  toFun x := ⟨x.1.conj, by rw [pt.pt_conj, x.2, h]⟩
  invFun x := ⟨x.1.conj, by rw [pt.pt_conj, x.2, pt.conj_symm h]⟩
  left_inv x := Subtype.ext (pt.conj_conj _)
  right_inv x := Subtype.ext (pt.conj_conj _)

variable (π : X ⟶ S) (h : s.conj = s')

theorem anConj_symm : (π.anConj h).symm = π.anConj (pt.conj_symm h) := rfl

@[simp] theorem anConj_val (x : π.An s) : (π.anConj h x).1 = x.1.conj := rfl

@[simp] theorem anConj_symm_val (x : π.An s') : ((π.anConj h).symm x).1 = x.1.conj := rfl

theorem antiAt_anConj (x : π.An s) : AntiAt (π.anConj h) x :=
  antiAt_subtype.mpr ((pt.antiAt_pt_conj _).comp_hol regAt_subtype_val)

theorem antiAt_anConj_symm (x : π.An s') : AntiAt (π.anConj h).symm x :=
  π.antiAt_anConj (pt.conj_symm h) x

theorem anSupport_anConj :
    (π.anSupport s').comp ⟨_, (π.anConj h).continuous⟩ = π.anSupport s :=
  ContinuousMap.ext (fun x => x.1.support_conj)

/-- Compatibility of conjugate and algebraic pullback. -/
theorem antiMap_anHolMap (r : X.Raw) :
    (HolSheaf.antiMap ⟨_, (π.anConj h).continuous⟩ (π.antiAt_anConj h)).rawMap
      ((π.anHolMap s').rawMap r) = (π.anHolMap s).rawMap r := by
  funext x
  change HolOs.antiPull _ (π.antiAt_anConj h x) ((π.anHolMap s').rawMap r (π.anConj h x)) = _
  obtain ⟨u,hu,e⟩ := X.exists_regAt (r x.1.support)
  have aux (t : S.pt ℂ) (y : π.An t) (ey : y.1.support = x.1.support) :
      (π.anHolMap t).rawMap r y = holGerm y (fun z : π.An t => z.1.eval u) := by
    rw [← anHolMap_apply π (by rw [ey]; exact hu)]
    have e' : r y.1.support = u y.1.support := by rw [ey,e]
    exact congrArg ((π.anHolMap t).stalk y) e'
  rw [aux _ (π.anConj h x) (by simp), aux _ _ rfl, HolOs.antiPull_holGerm]
  · simp [Function.comp_def]
  · exact regAt_eval (by simpa)

variable {π}

theorem anSq_anConj (f : X ⟶ Y) {π : X ⟶ S} {ρ : Y ⟶ T} (ν : S ⟶ T) (w : f ≫ ρ = π ≫ ν)
    (i : ν.pt s = t) (i' : ν.pt s' = t') (h' : t.conj = t') (x : π.An s) :
    f.anSq ν w i' (π.anConj h x) = ρ.anConj h' (f.anSq ν w i x) :=
  Subtype.ext (pt.pt_conj ..)

theorem an_anConj (f : X ⟶ Y) {π : X ⟶ S} {ρ : Y ⟶ S} (w : f ≫ ρ = π) (x : π.An s) :
    f.an w (π.anConj h x) = ρ.anConj h (f.an w x) :=
  Subtype.ext (pt.pt_conj ..)

/-- Conjugation as an iso. -/
def anPlotConj (π : X ⟶ S) (h : s.conj = s') :
    (PlotCat.conjugation .hol).obj (π.anPlot s) ≅ π.anPlot s' where
  hom := PlotCat.ofHom (π.anConj h ∘ Conjugate.down)
    (fun _ => (π.antiAt_anConj h _).comp antiAt_down)
  inv := PlotCat.ofHom (Conjugate.up ∘ (π.anConj h).symm)
    (fun x => antiAt_up.comp (π.antiAt_anConj_symm h x))
  hom_inv_id := PlotCat.hom_ext (fun x => congrArg Conjugate.up
    ((π.anConj h).symm_apply_apply (Conjugate.down x)))
  inv_hom_id := PlotCat.hom_ext ((π.anConj h).apply_symm_apply)

end Scheme.Hom

namespace SFT

variable (X : SFT S) (h : s.conj = s')

def anConj : X.pt s ≃ₜ X.pt s' := X.π.anConj h

@[simp] theorem anConj_val (x : X.pt s) : (X.anConj h x).1 = x.1.conj := rfl
@[simp] theorem anConj_symm_val (x : X.pt s') : ((X.anConj h).symm x).1 = x.1.conj := rfl

theorem anConj_symm : (X.anConj h).symm = X.anConj (Scheme.pt.conj_symm h) := rfl

theorem antiAt_anConj (x : X.pt s) : AntiAt (X.anConj h) x :=
  X.π.antiAt_anConj h x

theorem antiAt_anConj_symm (x : X.pt s') : AntiAt (X.anConj h).symm x :=
  X.π.antiAt_anConj_symm h x

theorem Hom.pt_anConj {X Y : SFT S} (f : X ⟶ Y) (x : X.pt s) :
    f.pt (X.anConj h x) = Y.anConj h (f.pt x) :=
  f.hom.an_anConj h f.over x

def anPlotConj :
    anPlotFunctor s ⋙ PlotCat.conjugation .hol ≅ anPlotFunctor s' :=
  NatIso.ofComponents (fun X => X.π.anPlotConj h) fun f =>
    PlotCat.hom_ext (fun x => (Hom.pt_anConj h f (Conjugate.down x)).symm)

theorem anPlotConj_hom_app (x : X.pt s) :
    (anPlotConj h).hom.app X (Conjugate.up x) = X.anConj h x := rfl

theorem anPlotConj_inv_app (x : X.pt s') :
    (anPlotConj h).inv.app X x = Conjugate.up ((X.anConj h).symm x) := rfl

theorem anPlotConj_BC (u : S ⟶ T) (h' : t.conj = t')
    (i : u.pt s = t) (i' : u.pt s' = t') (Y : SFT T) :
    (anPlotConj h).hom.app (Y.baseChange u) ≫ (anPlotBC u i').app Y =
      (PlotCat.conjugation .hol).map ((anPlotBC u i).app Y) ≫ (anPlotConj h').hom.app Y :=
  PlotCat.hom_ext fun x =>
    (Y.cart u).hom.anSq_anConj h u (Y.cart u).over i i' h' (Conjugate.down x)

end SFT
end AlgebraicGeometry
