module

public import OAI.NumberTheory.Transcendence.PeriodSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.PeriodSystems.PairFamily
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB

/-!
# Marked Betti bases of pair families

A closed pair over a marked base has chosen Betti bases on the universal
cover. Pulling back to a field-valued point gives a basis in each complex
embedding. The local-system conditions are tested on smooth varieties
mapping to the base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry CategoryTheory Module

/-- A map from a smooth variety over a field embedded into `ℂ`. -/
structure SmoothBaseChange (W : MarkedBase) where
  field : Type
  [fieldType : Field field]
  embedding : field →+* ℂ
  coefficients : W.field →+* field
  square : embedding.comp coefficients = algebraMap W.field ℂ
  source : SchFT field
  [smooth : Smooth source.π]
  hom : source.X ⟶ W.model.X
  over : hom ≫ W.model.π = source.π ≫ Sp.map coefficients

attribute [instance] SmoothBaseChange.fieldType SmoothBaseChange.smooth

variable {W : MarkedBase}

namespace SmoothBaseChange
variable (V : SmoothBaseChange W)

abbrev Points := V.source.pt (Sp.pt V.embedding)

def pointsMap : C(V.Points, W.model.pt (Sp.pt (algebraMap W.field ℂ))) :=
  SFT.anAlong (Sp.map V.coefficients) (by rw [Sp.map_pt, Sp.toRingHom_pt, V.square]) V.hom V.over

def testMap (U : Set V.Points) : C(U, W.model.X.pt ℂ) :=
  ⟨fun x => (V.pointsMap x.val).val,
    continuous_subtype_val.comp (V.pointsMap.continuous.comp continuous_subtype_val)⟩

end SmoothBaseChange

abbrev SmoothBaseChange.id (W : MarkedBase) : SmoothBaseChange W where
  field := W.field
  embedding := algebraMap W.field ℂ
  coefficients := .id _
  square := by rw [RingHom.comp_id]
  source := W.model
  hom := 𝟙 _
  over := by rw [Sp.map_id, Category.id_comp, Category.comp_id]

theorem SmoothBaseChange.id_pointsMap (x : (SmoothBaseChange.id W).Points) : (SmoothBaseChange.id W).pointsMap x = x :=
  Subtype.ext (Scheme.pt.pt_id x.val)

/-- Pair family with chosen markings on the universal cover. -/
structure MarkedPairFamily (W : MarkedBase) (n : Type) extends PairFamily W.model.X where
  degree : ℤ
  bettiBasis (t : W.Cover) : Basis n ℚ ((Cell.pair f).HB (W.coveringPoint t).val ℚ degree)

namespace MarkedPairFamily

variable {n : Type} (E : MarkedPairFamily W n)

abbrev cell := E.toPairFamily.cell

variable {k l : Type} [Field k] [Field l]

/-- Fiber over a field-valued point. -/
structure Fiber (y : W.model.X.pt k) where
  cell : Cell (SchFT k)
  π : Cell.Along cell E.cell y.hom
  cart : π.IsCart

def fiber (y : W.model.X.pt k) : E.Fiber y := ⟨_, E.cell.bc _, E.cell.isCart_bc _⟩

namespace Fiber
variable {E}
  {y : W.model.X.pt k} {z : W.model.X.pt l} (x : E.Fiber y) (w : E.Fiber z)

/-- Basis of the fiber. -/
def basis (s : k →+* ℂ) (t : W.Cover) (h : y.map s = (W.coveringPoint t).val) :
    Basis n ℚ (x.cell.HB (Sp.pt s) ℚ E.degree) :=
  (E.bettiBasis t).map (x.cart.pullBEquiv ℚ E.degree ((y.pt_hom s).trans h))

variable (u : k →+* l) (h : y.map u = z)

include h in
theorem square : Sp.map u ≫ y.hom = z.hom :=
  congrArg Scheme.pt.hom h

/-- Map induced by field change. -/
def baseChange : Cell.Along w.cell x.cell (Sp.map u) :=
  x.cart.lift w.π _ (square u h)

theorem baseChange_base : (x.baseChange w u h).base ≫ x.π.base = w.π.base :=
  x.cart.lift_base ..

theorem baseChange_isCart : (x.baseChange w u h).IsCart :=
  x.cart.isCart_lift w.cart _ _

end Fiber

/-- Basis at any presentation of the same complex point. -/
def basisAtPoint (t : W.Cover) (v : W.model.X.pt ℂ) (e : (W.coveringPoint t).val = v) :
    Basis n ℚ (E.cell.HB v ℚ E.degree) :=
  e ▸ E.bettiBasis t

/-- Matrix taking coordinates in b(t) to coordinates in b(u). -/
def basisTransition (t u : W.Cover) (e : W.coveringPoint t = W.coveringPoint u) : Matrix n n ℚ :=
  (E.bettiBasis u).toMatrix (E.basisAtPoint t _ (congrArg Subtype.val e))

variable {E} in
lemma Fiber.basis_eq {y : W.model.X.pt k} (x : E.Fiber y) (s : k →+* ℂ)
    (t : W.Cover) (h : y.map s = (W.coveringPoint t).val) (v : W.model.X.pt ℂ)
    (e : (W.coveringPoint t).val = v) :
    x.basis s t h = (E.basisAtPoint t v e).map (x.cart.pullBEquiv ℚ E.degree ((y.pt_hom s).trans (h.trans e))) := by
  subst v
  rfl

variable {E} in
lemma Fiber.basisTransition {y : W.model.X.pt k} (x : E.Fiber y) (s : k →+* ℂ)
    (t u : W.Cover) (ht : y.map s = (W.coveringPoint t).val) (hu : y.map s = (W.coveringPoint u).val) :
    (x.basis s u hu).toMatrix (x.basis s t ht) = E.basisTransition t u (Subtype.ext (ht.symm.trans hu)) := by
  rw [x.basis_eq _ _ ht _ (ht.symm.trans hu), Fiber.basis, Basis.toMatrix_map, MarkedPairFamily.basisTransition]
  exact congrArg (E.bettiBasis u).toMatrix (funext fun _ => by
    rw [Function.comp_apply, Basis.map_apply, LinearEquiv.symm_apply_apply])

/-- The marked Betti basis extends to local sections on every smooth
pullback, and evaluation in the fiber is injective on stalks. -/
structure HasLocalBettiBasis : Prop where
  /-- Restriction to the fiber injective on stalks. -/
  germ (V : SmoothBaseChange W) (U : Set V.Points) (hU : IsOpen U) (x : U)
    (z : E.cell.probeB (V.testMap U) ℚ E.degree) :
    E.cell.evB ℚ E.degree (V.testMap U) x rfl z = 0 →
    ∃ (O : Set V.Points) (h : O ⊆ U), IsOpen O ∧ x.val ∈ O ∧
      E.cell.resB ℚ E.degree (V.testMap O) (V.testMap U) (.inclusion h) (fun _ => rfl) z = 0
  /-- Locally sections realizing the basis through each marking. -/
  lift (V : SmoothBaseChange W) (x : V.Points) (t : W.Cover) (ht : W.coveringPoint t = V.pointsMap x) :
    ∃ (U : Set V.Points) (hx : x ∈ U) (_ : IsOpen U)
      (a : C(U, W.Cover)) (e : ∀ y : U, V.testMap U y = (W.coveringPoint (a y)).val),
      a ⟨x, hx⟩ = t ∧
      ∀ j, ∃ z, ∀ y : U, E.cell.evB ℚ E.degree (V.testMap U) y (e y) z = E.bettiBasis (a y) j

end MarkedPairFamily

end OAI.NumberTheory.Transcendence.PeriodSystems
