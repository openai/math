module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# Separating tangent vectors by sections

We use a condition `JetSeparatesAt` phrased at field-valued points.
It holds for the coordinate sections of any monomorphism into projective space,
and is stable under some operations like taking degree-d monomials.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {T S : Scheme.{0}} {f : T ⟶ S} {x : T}
  {ι κ : Type} {s : ι → T.Raw} {t : κ → T.Raw}

namespace Scheme.Hom

/-- A test on sections in the stalk at x: evaluations and first derivatives
detect scalars and tangent vectors, at points over x in arbitrary fields. -/
def JetSeparatesAt (f : T ⟶ S) (x : T) (s : ι → T.Raw) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] (y : T.pt K), y.support = x →
    ∀ (v : f.Tangent y) (a : K),
      (∀ i, v.raw (s i) = a * y.eval (s i)) → v = 0 ∧ a = 0

namespace JetSeparatesAt

theorem exists_isUnit (h : f.JetSeparatesAt x s) : ∃ i, IsUnit (s i x) := by
  by_contra! hn
  let y := (T.ptOs x).map (IsLocalRing.residue (T.Os x))
  have hy : y.support = x := by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]
  refine one_ne_zero (h y hy 0 1 fun i ↦ ?_).2
  rw [Tangent.zero_raw, one_mul, y.eval_def' x hy]
  exact (not_ne_iff.mp fun hi ↦ hn i ((isUnit_map_iff _ _).mp (isUnit_iff_ne_zero.mpr hi))).symm

theorem of_subfamily (h : f.JetSeparatesAt x s) (h' : ∀ i, ∃ j, t j = s i) :
    f.JetSeparatesAt x t := by
  intro _ _ y hy v a hv
  refine h y hy v a fun i ↦ ?_
  obtain ⟨j, e⟩ := h' i
  rw [← e]
  exact hv j

theorem mul_left (h : f.JetSeparatesAt x s) {u : T.Raw} (hu : IsUnit (u x)) :
    f.JetSeparatesAt x (fun i ↦ u * s i) := by
  intro K _ y hy v a hv
  have hu' : y.eval u ≠ 0 := by rw [y.eval_def' x hy]; exact (hu.map _).ne_zero
  obtain ⟨rfl, e⟩ := h y hy v (a - v.raw u / y.eval u) fun i ↦ by
    specialize hv i
    rw [Tangent.raw_mul, map_mul] at hv
    field_simp
    linear_combination hv
  simpa using e

theorem mul (h : f.JetSeparatesAt x s) (ht : ∃ j, IsUnit (t j x)) :
    f.JetSeparatesAt x (fun ij : ι × κ ↦ s ij.1 * t ij.2) := by
  obtain ⟨j, hj⟩ := ht
  exact (h.mul_left hj).of_subfamily fun i ↦ ⟨(i,j), mul_comm ..⟩

theorem pow (h : f.JetSeparatesAt x s) {n : ℕ} (hn : 0 < n) :
    f.JetSeparatesAt x (fun j : Fin n → ι ↦ ∏ a, s (j a)) := by
  obtain _ | n := n
  · omega
  obtain ⟨i, hi⟩ := h.exists_isUnit
  refine (h.mul_left (u := s i ^ n) (hi.pow _)).of_subfamily fun k ↦ ?_
  refine ⟨Fin.cons k (fun _ ↦ i), ?_⟩
  rw [Fin.prod_univ_succ, mul_comm]
  simp

end JetSeparatesAt
end Scheme.Hom

namespace PSpace

open scoped DualNumber


set_option backward.isDefEq.respectTransparency false in
/-- Projective coordinates of a monomorphism separate first-order jets. -/
theorem HasCoords.jetSeparatesAt (f : T ⟶ S) {g : T ⟶ PSpace ι}
    [Mono (prod.lift f g)] (h : HasCoords g s) (x : T) :
    f.JetSeparatesAt x s := by
  intro K _ y hy v a hv
  have e₁ : f.pt v.dualPt = f.pt (0 : f.Tangent y).dualPt :=
    v.pt_dualPt.trans (Scheme.Hom.Tangent.pt_dualPt _).symm
  have e₂ : g.pt v.dualPt = g.pt (0 : f.Tangent y).dualPt := by
    refine ((h.rep _).eq_iff_cross (h.rep _)).mpr fun i j ↦ ?_
    simp only [Scheme.Hom.Tangent.eval_dualPt, hv, Scheme.Hom.Tangent.zero_raw]
    ext <;> simp <;> ring
  have e : v = 0 := by
    apply Scheme.Hom.Tangent.dualPt_injective
    apply Scheme.pt.ext
    rw [← cancel_mono (prod.lift f g), prod.comp_lift, prod.comp_lift]
    exact congrArg₂ prod.lift (congrArg Scheme.pt.hom e₁) (congrArg Scheme.pt.hom e₂)
  obtain ⟨i, hi⟩ := (h.unimod y).exists_isUnit
  refine ⟨e, hi.mul_left_inj.mp ?_⟩
  rw [← hv i, e, Scheme.Hom.Tangent.zero_raw, zero_mul]

end PSpace
end AlgebraicGeometry
