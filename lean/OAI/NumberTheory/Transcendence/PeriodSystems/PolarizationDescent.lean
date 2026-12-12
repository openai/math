module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FramedSystems
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Pure
import OAI.NumberTheory.Transcendence.PeriodSystems.AnalyticBase
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.RingTheory.Localization.Integer

/-!
# Descent of polarizations along changes of marking

A polarization graph defined over the coordinate field is detected by
vectors of regular functions. Its invariance at two lifts of a point
then gives invariance under the transition between their Betti frames.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Groups Matrix PeriodRelations.Adelic.Polarization

variable {W : MarkedBase} {n : Type} [DecidableEq n] [Fintype n]
  {P : AffineProbe W qbar} {X : P.Frame n}

/-- The field generated over the algebraic numbers by the coordinates of a lifted point. -/
@[expose] def AffineProbe.coordinateField (P : AffineProbe W qbar) (u : P.LiftedPoint) :=
  (IntermediateField.adjoin qbar (Set.range (P.eval u))).restrictScalars ℚ

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma AffineProbe.exists_eval_eq_smul {ι : Type} [Fintype ι] {u : P.LiftedPoint} {x : ι → ℂ}
    (r : IsRationalPoint (P.coordinateField u) x) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ b, P.eval u ∘ b = d • x := by
  let s := Set.range (P.eval u)
  let B := Algebra.adjoin qbar s
  let K := IntermediateField.adjoin qbar s
  let y (i : ι) : K := ⟨x i, isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp r i)⟩
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) y
  have hb : B ≤ (P.eval u).range := Algebra.adjoin_le (Set.Subset.refl _)
  have lift (i) : ∃ a, P.eval u a = d.val.val * x i := by
    obtain ⟨t, e⟩ := h i
    have e' : t.val = d.val.val * x i := by
      rw [Algebra.smul_def] at e
      exact congrArg (fun t : K => t.val) e
    rw [← e']
    exact hb t.property
  choose b eb using lift
  refine ⟨d.val.val, ?_, b, funext eb⟩
  exact fun z => nonZeroDivisors.ne_zero d.property (Subtype.ext z)

/-- Polarization graphs in two frames coincide if regular vectors in the first
graph also belong to the second graph at the same affine point. -/
theorem AffineProbe.Frame.polarization_eq_of_eval_eq (w : ℤ) (L : Lag n) (u v : P.LiftedPoint) (e : P.eval u = P.eval v)
    (d : DefinedOver (P.coordinateField u) (SetLike.coe (prism w (X u) L)))
    (g : ∀ b, P.eval u ∘ b ∈ prism w (X u) L → P.eval v ∘ b ∈ prism w (X v) L) :
    prism w (X u) L = prism w (X v) L := by
  refine Submodule.eq_of_le_of_finrank_eq (d.le_of_rat ?_)
    ((finrank_glSub ..).trans (finrank_glSub ..).symm)
  intro x hx r
  obtain ⟨c, nz, b, bx⟩ := P.exists_eval_eq_smul r
  rw [← (prism w (X v) L).smul_mem_iff nz, ← bx]
  rw [e]
  exact g b (bx.symm ▸ (prism w (X u) L).smul_mem c hx)

/-- Invariance of the de Rham graph at equal evaluations implies invariance
of the Betti graph under the shift between their markings. -/
theorem MarkedBettiData.AgreesWith.shift_preserves_polarization
    {M : MarkedBettiData W n} (reads : M.AgreesWith X) (w : ℤ) (L : Lag n)
    (u : P.LiftedPoint)
    (g : ∀ v, P.eval u = P.eval v → prism w (X u) L = prism w (X v) L) (t : W.Cover)
    (e : W.coveringPoint (P.lift u) = W.coveringPoint t) :
    glSub (dup (M.shift _ _ e) 1) L = L := by
  let v : P.LiftedPoint := ⟨⟨P.point u, t⟩, (congrArg Subtype.val e).symm.trans (P.coveringPoint u)⟩
  apply (prism w (X v)).injective
  change prism w (X v) (glSub (dup (M.shift (P.lift u) (P.lift v) e) 1) L) = _
  rw [reads.shift u v rfl, prism, ← glSub_mul, ← dup_mul, mul_inv_cancel_left, mul_one]
  exact g v rfl

/-- The value of a locally constant Betti shift can be represented over any
chosen marking of the connected universal cover. -/
theorem MarkedBettiData.Valid.exists_shift_eq {M : MarkedBettiData W n} (v : M.Valid) (t s u : W.Cover)
    (e : W.coveringPoint s = W.coveringPoint u) : ∃ (t' : W.Cover) (e' : W.coveringPoint t = W.coveringPoint t'),
      M.shift s u e = M.shift t t' e' := by
  obtain ⟨g, ⟨hu, hg⟩, _⟩ := W.covering.existsUnique_continuousMap_lifts
    ⟨W.coveringPoint, W.covering.continuous⟩ s u e.symm
  subst u
  let j (y : W.Cover) : {p : W.Cover × W.Cover // W.coveringPoint p.1 = W.coveringPoint p.2} :=
    ⟨⟨y, g y⟩, (congrFun hg _).symm⟩
  have cj : Continuous j := (continuous_id.prodMk g.continuous).subtype_mk _
  exact ⟨g t, (j t).property, (v.lc.comp_continuous cj).apply_eq_of_preconnectedSpace s t⟩

end OAI.NumberTheory.Transcendence.PeriodSystems
