module

public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.FRepMatrix
public import Mathlib.Topology.Algebra.Group.Matrix
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.FRep.FRepConjMap
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Composition by a representation of a product of GL's

Relation, using arbitrary bases. Existence and uniqueness on unitary inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H J : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

abbrev CGL (m : ℕ) := (Matrix (Fin m) (Fin m) ℂ)ˣ
abbrev PiGL (n : J → ℕ) := ∀ j, CGL (n j)

/-- Standard representation. -/
def std (m : ℕ) : FRep ℂ (CGL m) := .ofMatrix (Units.coeHom _)

def piStd (n : J → ℕ) (j : J) : FRep ℂ (PiGL n) :=
  (std (n j)).comp (Pi.evalMonoidHom _ j)

variable {n : J → ℕ}

/-- `Q` is obtained by composing the `P` with `r`. -/
def IsComposite (r : FRep ℂ (PiGL n)) (P : J → Param G) (Q : Param G) : Prop :=
  ∃ f : G →ₜ* PiGL n,
    (∀ j, (P j).rep.Iso ((piStd n j).comp f.toMonoidHom)) ∧
    Q.rep.Iso (r.comp f.toMonoidHom)

private lemma conjugate (f g : G →ₜ* PiGL n) (j : J)
    (h : ((piStd n j).comp f.toMonoidHom).Iso ((piStd n j).comp g.toMonoidHom)) :
    ∃ u : CGL (n j), ∀ x, u * f x j = g x j * u := by
  obtain ⟨e⟩ := h
  let v : (Module.End ℂ (Fin (n j) → ℂ))ˣ :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  let a := Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (n j))
  refine ⟨Units.map a.symm.toMonoidHom v, fun x ↦ Units.ext (a.injective ?_)⟩
  change a (a.symm v * _) = a (_ * a.symm v)
  rw [map_mul, map_mul, a.apply_symm_apply]
  exact e.isIntertwining' x

variable {r : FRep ℂ (PiGL n)} {P : J → Param G} {Q Q' : Param G}

/-- Any bases give a representation isomorphic to the composite. -/
theorem IsComposite.any (h : IsComposite r P Q) (g : G →ₜ* PiGL n)
    (hg : ∀ j, (P j).rep.Iso ((piStd n j).comp g.toMonoidHom)) :
    Q.rep.Iso (r.comp g.toMonoidHom) := by
  obtain ⟨f,hf,hQ⟩ := h
  choose u hu using fun j ↦ conjugate f g j ((hf j).symm.trans (hg j))
  exact hQ.trans ⟨r.conjMapEquiv _ _ u fun x ↦ funext fun j ↦ hu j x⟩

theorem IsComposite.unique (h : IsComposite r P Q) (h' : IsComposite r P Q') : Q = Q' := by
  obtain ⟨g,hg,hQ'⟩ := h'
  apply Param.ext
  simpa only [Param.char_rep] using ((h.any g hg).trans hQ'.symm).char

theorem IsComposite.dim (h : IsComposite r P Q) : Q.dim = r.dim := by
  obtain ⟨_,_,h⟩ := h
  exact h.dim

private abbrev U (m : ℕ) := unitary (Matrix (Fin m) (Fin m) ℂ)

private lemma closed (m : ℕ) : IsClosed (U m : Set (Matrix (Fin m) (Fin m) ℂ)) :=
  (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)

open scoped Matrix.Norms.Elementwise in
private theorem compact (m : ℕ) : CompactSpace (U m) := by
  change CompactSpace ↥(U m : Set (Matrix (Fin m) (Fin m) ℂ))
  rw [← isCompact_iff_compactSpace]
  apply (isCompact_closedBall 0 1).of_isClosed_subset
  · exact closed m
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hx

private def incl (m : ℕ) : U m →ₜ* CGL m :=
  ⟨Unitary.toUnits, Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_subtype_val.star⟩⟩

private def inclPi (n : J → ℕ) : (∀ j, U (n j)) →ₜ* PiGL n where
  toFun x j := incl _ (x j)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  continuous_toFun := continuous_pi fun _ ↦ (incl _).continuous.comp (continuous_apply _)

set_option backward.isDefEq.respectTransparency.types false in
private lemma model (p : Param G) (m : ℕ) (hp : p.Unitary) (hm : p.dim = m) :
    ∃ f : G →ₜ* U m, p.rep.Iso ((std m).comp ((incl m).comp f).toMonoidHom) := by
  obtain ⟨Y,e⟩ := hp
  have hd : Y.dim = m := Y.dim_rep.symm.trans (e.dim.symm.trans hm)
  rw [← hd]
  refine ⟨⟨Y.ρ.codRestrict _ Y.unitary, Y.continuous_ρ.subtype_mk _⟩, e.trans ?_⟩
  refine ⟨.mk (WithLp.linearEquiv 2 ℂ _) fun g ↦ LinearMap.ext fun x ↦ ?_⟩
  change WithLp.ofLp ((Y.ρ g).toEuclideanLin x) = Matrix.toLin' (Y.ρ g) x.ofLp
  simp

/-- Existence of the composite on unitary inputs. -/
theorem exists_composite (hr : r.IsContinuous)
    (hu : ∀ j, (P j).Unitary) (hd : ∀ j, (P j).dim = n j) :
    ∃ Q : Param G, Q.Unitary ∧ IsComposite r P Q := by
  let (j : J) := compact (n j)
  choose f hf using fun j ↦ model (P j) (n j) (hu j) (hd j)
  let F : G →ₜ* (∀ j, U (n j)) :=
    { toFun x j := f j x
      map_one' := funext fun _ ↦ map_one _
      map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
      continuous_toFun := continuous_pi fun j ↦ (f j).continuous }
  let g := (inclPi n).comp F
  let X := r.comp g.toMonoidHom
  have hX : X.UNITARY :=
    (hr.comp (inclPi n).toMonoidHom (inclPi n).continuous).unitary.comp F.toMonoidHom F.continuous
  exact ⟨X.toParam hX.isContinuous, unitary_of_char hX rfl, g, hf, rep_iso _ hX.semisimple rfl⟩

/-- Stability under restriction for unitary inputs and outputs. -/
theorem IsComposite.comp (h : IsComposite r P Q) (hu : ∀ j, (P j).Unitary)
    (hQ : Q.Unitary) (f : H →ₜ* G) :
    IsComposite r (fun j ↦ (P j).comp f) (Q.comp f) := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g.comp f, fun j ↦ ((hu j).rep_comp f).trans ((hg j).comp f.toMonoidHom),
    (hQ.rep_comp f).trans (e.comp f.toMonoidHom)⟩

end OAI.NumberTheory.Langlands.Param
