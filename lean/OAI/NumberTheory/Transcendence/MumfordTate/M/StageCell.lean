module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeAlong

/-!
# Cells in the measuring family

Cell versions of diagrams on the various bases; maps between them.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence

namespace Cube

@[reassoc]
lemma along_factor_base {ι : Type} [LinearOrder ι] [Fintype ι]
    {S T U : Scheme} {u : S ⟶ U} {v : T ⟶ U}
    {A : Cube ι ⥤ SFT S} {B : Cube ι ⥤ SFT T} {C : Cube ι ⥤ SFT U}
    (a : SFT.CartNat u A C) (b : SFT.CartNat v B C) (w : S ⟶ T) (e : w ≫ v = u) :
    (along (a.factor b w e)).base ≫ (along b).base = (along a).base := by
  have := along_comp (a.factor b w e) b
  rw [SFT.CartNat.factor_comp, along_cast] at this
  simpa using congrArg Cell.Along.base this.symm

end Cube

namespace MumfordTate.M.Stage

variable (S : Stage)
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ D]

/-! ### Coordinates -/

abbrev Chart := MeasuringChart S.C.s S.C.D

abbrev place (x : A) := S.C.aff.place (algebraMap ℚ A) x

abbrev R := S.C.line.R

abbrev ev (x : A) (hx : S.On x) : S.R →+* A :=
  (S.C.line.eval (algebraMap ℚ A) x hx).toRingHom

lemma ev_t (x : A) (hx : S.On x) : S.ev x hx S.C.line.t = x := S.C.line.eval_t ..


@[reassoc (attr := simp)]
lemma ev_ord (x : A) (hx : S.On x) :
    Sp.map (S.ev x hx) ≫ S.C.ord = S.place x := S.C.eval_ord ..

@[reassoc]
lemma map_place (x : A) (f : A →+* B) : Sp.map f ≫ S.place x = S.place (f x) := by
  rw [place, MeasuringChart.map_place, Subsingleton.elim (f.comp _) (algebraMap ℚ B)]

lemma comp_ev {x : A} (hx : S.On x) {y : B} (hy : S.On y)
    (f : A →+* B) (e : f x = y) :
    f.comp (S.ev x hx) = S.ev y hy := by
  apply Function.LeftInverse.injective Sp.pre_map
  rw [Sp.map_comp, ← cancel_mono S.C.ord, Category.assoc, ev_ord, map_place, e, ev_ord]

lemma On.isUnit {S : Stage} {x : A} (hx : S.On x) : IsUnit x := by
  obtain ⟨_, _, e⟩ := S.anchor.shape
  rw [On, e, eval₂_mul, eval₂_X] at hx
  exact isUnit_of_mul_isUnit_left hx

lemma on_t : S.On S.C.line.t := S.C.line.eval_isUnit (ι := algebraMap ℚ S.R) ⟨RingHom.id _, fun _ => rfl⟩

/-- Realization of the ordinary locus in a chart. -/
structure Lift (c : S.Chart) where
  map : ℚ[X] →+* S.R
  eq : Sp.map map ≫ c.inc = S.C.ord

abbrev first : S.Lift S.C.aff :=
  ⟨algebraMap _ _, rfl⟩

abbrev second : S.Lift S.C.inv :=
  ⟨eval₂RingHom (algebraMap ℚ _) ↑(S.on_t.isUnit.unit⁻¹), by
    rw [S.C.ord_eq_place]
    exact (S.C.transition _ _).symm⟩

def At (c : S.Chart) (x t : A) : Prop :=
  c.place (algebraMap ℚ A) t = S.place x

section
variable {S} {c : S.Chart}

lemma At.push {x t : A} (h : S.At c x t) (f : A →+* B) :
    S.At c (f x) (f t) := by
  rw [At, ← S.map_place, ← h, MeasuringChart.map_place,
    Subsingleton.elim (f.comp _) (algebraMap ℚ B)]

lemma At.map_eq {x t : A} (h : S.At c x t) (c' : S.Lift c) (hx : S.On x) :
    (S.ev x hx).comp c'.map = eval₂RingHom (algebraMap ℚ A) t := by
  apply Function.LeftInverse.injective Sp.pre_map
  rw [← cancel_mono c.inc, Sp.map_comp, Category.assoc, c'.eq, ev_ord]
  exact h.symm

lemma At.isUnit {x t : A} (h : S.At c x t) (hx : S.On x) :
    IsUnit (c.d.eval₂ (algebraMap ℚ A) t) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra ne
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ ne
  let p : Sp A := (⟨I, hI.isPrime⟩ : PrimeSpectrum A)
  apply S.C.aff.place_regular _ x hx p
  change S.place x p ∈ _
  rw [← h, MeasuringChart.place_mem_support]
  rw [Ideal.span_singleton_le_iff_mem] at hle
  exact hle

lemma Lift.map_eq (c' : S.Lift c) :
    c'.map = eval₂RingHom (algebraMap ℚ S.R) (c'.map X) := by
  apply Polynomial.ringHom_ext
  · intro q
    rw [coe_eval₂RingHom, eval₂_C]
    exact DFunLike.congr_fun (Subsingleton.elim (c'.map.comp Polynomial.C) (algebraMap ℚ S.R)) q
  · simp

lemma Lift.at_t (c' : S.Lift c) : S.At c S.C.line.t (c'.map X) := by
  rw [At, MeasuringChart.place, ← c'.map_eq, c'.eq]
  exact S.C.ord_eq_place

lemma Lift.d_unit (c' : S.Lift c) : IsUnit (c'.map c.d) := by
  rw [c'.map_eq]
  exact c'.at_t.isUnit S.on_t

lemma Lift.locate (c' : S.Lift c) (x : A) (hx : S.On x) :
    S.At c x (S.ev x hx (c'.map X)) := by
  simpa only [ev_t] using c'.at_t.push (S.ev x hx)

end

lemma at_aff (x : A) : S.At S.C.aff x x := rfl

lemma at_inv {K : Type} [Field K] [Algebra ℚ K] {x : K} (hx : S.On x) :
    S.At S.C.inv x x⁻¹ := by
  have := (S.C.transition_place (algebraMap ℚ K) hx.isUnit.unit).symm
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec] at this
  exact this

/-! ### Diagrams and cells -/

abbrev J := Cube (Fin S.n)
abbrev fibers (x : A) := S.C.fiber (algebraMap ℚ A) x

abbrev atLine : Cell (SFT S.C.S) := Cube.cell S.C.F
abbrev atChart (c : S.Chart) : Cell (SchFT ℚ[X]) := Cube.cell (S.C.chart c)
abbrev atOrdinary : Cell (SchFT S.R) := Cube.cell S.C.ordinary
abbrev atPt (x : A) : Cell (SchFT A) := Cube.cell (S.fibers x)

lemma projective_atLine (i) : IsProjective (S.atLine.X i).π := S.C.ncf.projective i

lemma projective_atChart (c : S.Chart) (i) :
    IsProjective ((S.atChart c).X i).π := S.C.projective_chart c i

lemma projective_atOrdinary (i) :
    IsProjective (S.atOrdinary.X i).π := S.C.projective_ordinary i

lemma projective_atPt (x : A) (i) :
    IsProjective ((S.atPt x).X i).π := S.C.projective_fiber _ x i

lemma smooth_atOrdinary (i) : Smooth (S.atOrdinary.X i).π := S.C.smooth_ordinary i

lemma smooth_atPt (x : A) (hx : S.On x) (i) :
    Smooth ((S.atPt x).X i).π := S.C.smooth_fiber _ x hx i

abbrev fiberCart (x : A) : SFT.CartNat (S.place x) (S.fibers x) S.C.F :=
  S.C.fiberCart _ x

abbrev changeCart {x : A} {y : B} (f : A →+* B) (e : f x = y) :
    SFT.CartNat (Sp.map f) (S.fibers y) (S.fibers x) :=
  S.C.fiberToFiber f (Subsingleton.elim ..) e

variable {c : S.Chart}

abbrev ptOrdCart (x : A) (hx : S.On x) :
    SFT.CartNat (Sp.map (S.ev x hx)) (S.fibers x) S.C.ordinary :=
  S.C.fiberToOrdinary _ x hx

abbrev ptChartCart {x t : A} (e : S.At c x t) :
    SFT.CartNat (Sp.map (eval₂RingHom (algebraMap ℚ A) t)) (S.fibers x) (S.C.chart c) :=
  (S.fiberCart x).factor (S.C.chartCart c) _ e

abbrev ordChartCart (c' : S.Lift c) :
    SFT.CartNat (Sp.map c'.map) S.C.ordinary (S.C.chart c) :=
  S.C.ordinaryCart.factor (S.C.chartCart c) _ c'.eq

/-! ### Along between cells -/

def chartLine (c : S.Chart) : Cell.Along (S.atChart c) S.atLine c.inc :=
  Cube.along (S.C.chartCart c)

def ordLine : Cell.Along S.atOrdinary S.atLine S.C.ord :=
  Cube.along S.C.ordinaryCart

def ptLine (x : A) : Cell.Along (S.atPt x) S.atLine (S.place x) :=
  Cube.along (S.fiberCart x)

def ordChart (c' : S.Lift c) :
    Cell.Along S.atOrdinary (S.atChart c) (Sp.map c'.map) :=
  Cube.along (S.ordChartCart c')

def ptChart {x t : A} (e : S.At c x t) :
    Cell.Along (S.atPt x) (S.atChart c) (Sp.map (eval₂RingHom (algebraMap ℚ A) t)) :=
  Cube.along (S.ptChartCart e)

def ptOrd (x : A) (hx : S.On x) :
    Cell.Along (S.atPt x) S.atOrdinary (Sp.map (S.ev x hx)) :=
  Cube.along (S.ptOrdCart x hx)

def change {x : A} {y : B} (f : A →+* B) (e : f x = y) :
    Cell.Along (S.atPt y) (S.atPt x) (Sp.map f) :=
  Cube.along (S.changeCart f e)

lemma isCart_chartLine (c : S.Chart) : (S.chartLine c).IsCart :=
  Cube.isCart_along _

lemma isCart_ordLine : S.ordLine.IsCart := Cube.isCart_along _

lemma isCart_ptLine (x : A) : (S.ptLine x).IsCart := Cube.isCart_along _

lemma isCart_ordChart (c' : S.Lift c) : (S.ordChart c').IsCart :=
  Cube.isCart_along _

lemma isCart_ptChart {x t : A} (e : S.At c x t) : (S.ptChart e).IsCart :=
  Cube.isCart_along _

lemma isCart_ptOrd (x : A) (hx : S.On x) : (S.ptOrd x hx).IsCart :=
  Cube.isCart_along _

lemma isCart_change {x : A} {y : B} (f : A →+* B) (e : f x = y) : (S.change f e).IsCart :=
  Cube.isCart_along _

/-! ### Coherence

Identities on `base`; translate to identities on `Along` by
`Cell.Along.base_injective` if needed. -/

@[reassoc (attr := simp)]
lemma ordChart_base (c' : S.Lift c) :
    (S.ordChart c').base ≫ (S.chartLine c).base = S.ordLine.base :=
  Cube.along_factor_base ..

@[reassoc (attr := simp)]
lemma ptChart_base {x t : A} (e : S.At c x t) :
    (S.ptChart e).base ≫ (S.chartLine c).base = (S.ptLine x).base :=
  Cube.along_factor_base ..

@[reassoc (attr := simp)]
lemma ptOrd_base (x : A) (hx : S.On x) :
    (S.ptOrd x hx).base ≫ S.ordLine.base = (S.ptLine x).base :=
  Cube.along_factor_base ..

@[reassoc (attr := simp)]
lemma change_base {x : A} {y : B} (f : A →+* B) (e : f x = y) :
    (S.change f e).base ≫ (S.ptLine x).base = (S.ptLine y).base :=
  Cube.along_factor_base ..

lemma ordChart_line (c' : S.Lift c) :
    (S.ordChart c').comp' (S.chartLine c) _ c'.eq = S.ordLine := by
  apply Cell.Along.base_injective
  simp

set_option backward.isDefEq.respectTransparency false in
lemma ptChart_line {x t : A} (e : S.At c x t) :
    (S.ptChart e).comp' (S.chartLine c) _ e = S.ptLine x := by
  apply Cell.Along.base_injective
  simp

lemma ptOrd_line (x : A) (hx : S.On x) :
    (S.ptOrd x hx).comp' S.ordLine _ (S.ev_ord x hx) = S.ptLine x := by
  apply Cell.Along.base_injective
  simp

lemma change_line {x : A} {y : B} (f : A →+* B) (e : f x = y) :
    (S.change f e).comp' (S.ptLine x) _ (by rw [map_place, e]) = S.ptLine y := by
  apply Cell.Along.base_injective
  simp

lemma ptOrd_chart {x t : A} (hx : S.On x) (c' : S.Lift c) (e : S.At c x t) :
    (S.ptOrd x hx).comp' (S.ordChart c') _
      (by rw [← Sp.map_comp, e.map_eq c' hx]) = S.ptChart e := by
  apply (S.isCart_chartLine c).hom_ext
  simp

lemma change_ord {x : A} {y : B} (f : A →+* B) (e : f x = y)
    (hx : S.On x) (hy : S.On y) :
    (S.change f e).comp' (S.ptOrd x hx) _
      (by rw [← Sp.map_comp, S.comp_ev hx hy f e]) = S.ptOrd y hy := by
  apply S.isCart_ordLine.hom_ext
  simp

lemma change_chart {x t : A} {y u : B} (f : A →+* B) (e : f x = y)
    (ea : S.At c x t) (eb : S.At c y u) :
    (S.change f e).comp' (S.ptChart ea) _
      (by
        rw [← cancel_mono c.inc, Category.assoc]
        change _ ≫ c.place _ _ = c.place _ _
        rw [ea, eb, map_place, e]) = S.ptChart eb := by
  apply (S.isCart_chartLine c).hom_ext
  simp

lemma change_change {x : A} {y : B} {z : D}
    (f : A →+* B) (e : f x = y) (g : B →+* D) (e' : g y = z) :
    (S.change g e').comp' (S.change f e) _ (Sp.map_comp _ _).symm =
      S.change (g.comp f) (by rw [RingHom.comp_apply, e, e']) := by
  apply (S.isCart_ptLine x).hom_ext
  simp

lemma change_id (x : A) :
    (S.change (x := x) (RingHom.id _) rfl).cast Sp.map_id = Cell.Along.id _ := by
  apply (S.isCart_ptLine x).hom_ext
  simp

end MumfordTate.M.Stage
end OAI.NumberTheory.Transcendence
