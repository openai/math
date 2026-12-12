module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Paths
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Singular cohomology basis for the marked multiplicative group

Via positive loop and paths to the marks. Also verify that we have
a closed immersion when all marks are distinct.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SFT Betti Cell
open Cx.fiber

variable {k ι : Type} [Field k] [Finite ι]
variable {s : k →+* ℂ} {marks : ι → kˣ}

/-- Same argument as `SFT.closed_mark`, without algebraic closure. -/
lemma closed_mark_field {X : SchFT k} {d : ι → (base (Sp k) ⟶ X)}
    (hd : Function.Injective d) :
    IsClosedImmersion (markMap d).hom := by
  have := stalks_mark d
  constructor
  rw [Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨(markMap d).hom.continuous, ?_, closedMap_mark d⟩
  intro x y h
  obtain ⟨i,x,rfl⟩ := mark_cases _ x
  obtain ⟨j,y,rfl⟩ := mark_cases _ y
  let p : Sp k := IsLocalRing.closedPoint k
  obtain rfl := Subsingleton.elim x p
  obtain rfl := Subsingleton.elim y p
  have he : d i = d j := by
    rw [← markIn_markMap d i, ← markIn_markMap d j]
    exact X.sectionEquiv.symm.injective (X.support_injective h)
  rw [hd he]

lemma closed_includeMarks (h : Function.Injective (fun i : Option ι => i.elim 1 marks)) :
    IsClosedImmersion (includeMarks marks).hom := by
  refine closed_mark_field (fun i j eq => h ?_)
  apply Sp.globalUnit.injective
  rw [← Gm.sectionOf_coord, ← Gm.sectionOf_coord]
  exact congrArg (fun f : base (Sp k) ⟶ Gm k => f.hom.unitMap (Gm.coord k)) eq

namespace Choice
variable (L : Choice s marks)

section
variable {A : Type} [AddCommGroup A]

lemma relValue_none (x : relCohom A (incl s marks) 1) :
    relValue (incl s marks) (L.path none) x =
    loopValue (Gm.loop (Sp.pt s)) ((π (Betti.pull A (incl s marks))).H 1 x) := by
  rw [relValue_loop, loopValue_congr L.path_none]

lemma rel_ext (x y : relCohom A (incl s marks) 1)
    (h : ∀ i, relValue (incl s marks) (L.path i) x = relValue (incl s marks) (L.path i) y) :
    x = y := by
  have hnone := h none
  rw [relValue_none, relValue_none] at hnone
  obtain ⟨c, hc⟩ := ((les (Betti.pull A (incl s marks))).left (show (0 : ℤ)+1=1 by decide)
      (x-y)).mp (by rw [map_sub, (Gm.loopValue_bijective _).injective hnone, sub_self])
  rw [← sub_eq_zero, ← hc, (les _).right _ c]
  have e (z) : value z c = value (label ι s none) c := by
    obtain ⟨i,rfl⟩ := (label ι s).surjective z
    rw [← sub_eq_zero, ← relValue_δ (incl s marks) (L.path i) c, hc, map_sub, h, sub_self]
  exact exists_pull_value _ _ (fun z w _ => (e z).trans (e w).symm)

lemma exists_rel (v : Option ι → A) :
    ∃ x : relCohom A (incl s marks) 1,
      ∀ i, relValue (incl s marks) (L.path i) x = v i := by
  obtain ⟨b,hb⟩ := (Gm.loopValue_bijective (Sp.pt s)).surjective (v none)
  have h0 : (Betti.pull A (incl s marks)).H 1 b = 0 := by
    refine loopValue_ext (fun z p => ?_)
    have e : p = .refl z := Path.ext (funext fun _ =>
      (PreconnectedSpace.constant inferInstance p.continuous).trans p.source)
    rw [e, loopValue_refl, loopValue_refl]
  obtain ⟨x,hx⟩ := ((les _).mid 1 b).mp h0
  let f i := v i - relValue (incl s marks) (L.path i) x
  have he : f none = 0 := by unfold f; rw [relValue_none, hx, hb, sub_self]
  obtain ⟨c,hc⟩ := exists_value (fun z => f ((label ι s).symm z)) (by
    rintro z w ⟨p⟩
    rw [p.source.symm.trans ((PreconnectedSpace.constant inferInstance p.continuous).trans p.target)])
  refine ⟨δ (Betti.pull A (incl s marks)) (by decide) c + x, fun i => ?_⟩
  rw [map_add, relValue_δ, hc, hc, Equiv.symm_apply_apply, Equiv.symm_apply_apply, he, sub_zero]
  exact sub_add_cancel _ _

end

variable (R : Type) [Ring R]

/-- Identification via periods against the paths. -/
def evalEquiv : (cell marks).HB (Sp.pt s) R 1 ≃ₗ[R] (Option ι → R) :=
  LinearEquiv.ofBijective (LinearMap.pi L.eval) (by
    constructor
    · intro x y h
      exact (pairB (Sp.pt s) R 1 (includeMarks marks)).injective
        (L.rel_ext _ _ (fun i => congrFun h i))
    · intro v
      obtain ⟨x,hx⟩ := L.exists_rel v
      obtain ⟨y, rfl⟩ := (pairB (Sp.pt s) R 1 (includeMarks marks)).surjective x
      exact ⟨y, funext hx⟩)

lemma evalEquiv_apply (x) (i) :
    L.evalEquiv R x i = L.eval i x := rfl

/-- Cohomology basis dual to the paths. -/
def basis : Module.Basis (Option ι) R ((cell marks).HB (Sp.pt s) R 1) :=
  (Pi.basisFun R (Option ι)).map (L.evalEquiv R).symm

lemma basis_repr (x) (i) : (L.basis R).repr x i = L.eval i x := by
  simp [basis, evalEquiv_apply]

lemma eval_basis [DecidableEq ι] (i j) :
    L.eval i (L.basis R j) = if i = j then 1 else 0 := by
  rw [← basis_repr, Module.Basis.repr_self_apply]
  simp only [eq_comm (a := j)]

end Choice

end OAI.NumberTheory.Transcendence.MumfordTate.Example
