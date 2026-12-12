module

public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import OAI.NumberTheory.Transcendence.Groups.Quiver.Algebra
public import OAI.NumberTheory.Transcendence.Groups.GLCartier

/-!
# Tensor quiver local spanning

Under countable coverage, maximal ideals of the shift algebra have
residue field ℂ. Under nondegeneracy this makes each shift matrix
invertible. These matrices therefore solve a GL diagram in the shift
algebra. By GLCartier they bind the linear span of complex solutions;
the unit coefficient extracts the original operators.
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Cardinal
open scoped Kronecker


section

variable {K R : Type*} [Field K] [Uncountable K]

lemma isAlgebraic_of_rank_le_aleph0 [Field R] [Algebra K R]
    (hr : Module.rank K R ≤ ℵ₀) : Algebra.IsAlgebraic K R := by
  constructor
  intro x
  by_contra ht
  have hc := (Transcendental.linearIndependent_sub_inv ht).cardinal_lift_le_rank
  exact not_lt_of_ge hr (aleph0_lt_lift.mp
    (lt_of_lt_of_le (aleph0_lt_lift.mpr aleph0_lt_mk) hc))

variable [IsAlgClosed K] [CommRing R] [Algebra K R]

lemma isUnit_of_rank_le_aleph0 (hr : Module.rank K R ≤ ℵ₀)
    {a : R} (h : ∀ f : R →ₐ[K] K, f a ≠ 0) : IsUnit a := by
  by_contra hn
  obtain ⟨m, hm, ha⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ K m
  have : Algebra.IsAlgebraic K (R ⧸ m) := isAlgebraic_of_rank_le_aleph0
    ((q.toLinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ_surjective K m)).trans hr)
  let f : R ⧸ m →ₐ[K] K := IsAlgClosed.lift
  have he : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (ha (Ideal.subset_span (Set.mem_singleton _)))
  exact h (f.comp q) (by rw [AlgHom.comp_apply, he, map_zero])

lemma isUnit_mat_of_rank_le_aleph0 (hr : Module.rank K R ≤ ℵ₀)
    {n : Type*} [DecidableEq n] [Fintype n] {a : Matrix n n R}
    (h : ∀ f : R →ₐ[K] K, IsUnit (a.map f)) : IsUnit a := by
  refine (isUnit_iff_isUnit_det a).mpr (isUnit_of_rank_le_aleph0 hr (fun f => ?_))
  rw [AlgHom.map_det]
  exact ((isUnit_iff_isUnit_det _).mp (h f)).ne_zero

end

namespace TensorQuiver

variable {V : Type*} (Q : TensorQuiver V)

/-- Pairing constraint. -/
inductive Pair (u v : V) :
    ∀ (w : V), Matrix (Q.d w) (Q.d u × Q.d v) ℂ → Prop where
  | mk : Pair u v (Q.prod u v) (Q.incl u v)

/-- Diagram imposing tensoriality. -/
def diagram : GLDiagram (fun v => Q.d v) ℂ where
  fixed v := v = Q.unit
  arr := Q.Intertwines
  pair := Q.Pair
  identity _ _ _ := by simp

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Tensor solution in A, not yet assumed invertible. -/
structure Solution (x : ∀ v, Matrix (Q.d v) (Q.d v) A) : Prop where
  comm {v w : V} {f} : Q.Intertwines v w f →
    x w * f.map (algebraMap ℂ A) = f.map (algebraMap ℂ A) * x v
  unit : x Q.unit = 1
  prod (u v : V) :
    x (Q.prod u v) * (Q.incl u v).map (algebraMap ℂ A) =
      (Q.incl u v).map (algebraMap ℂ A) * (x u ⊗ₖ x v)

lemma holds_iff_solution {x : ∀ v, GL (Q.d v) A} :
    Q.diagram.Holds (algebraMap ℂ A) x ↔ Q.Solution (fun v => (x v).val) := by
  constructor
  · exact fun h => ⟨fun hf => h.arr hf, congrArg Units.val (h.fixed rfl),
      fun _ _ => h.pair .mk⟩
  · intro h
    refine ⟨?_, fun hf => h.comm hf, ?_⟩
    · rintro _ rfl
      exact Units.ext h.unit
    · rintro _ _ _ _ ⟨⟩
      exact h.prod _ _

lemma solution_iff {g : Q.Family} : Q.Solution g ↔ Q.IsTensor g :=
  ⟨fun h => ⟨⟨fun _ _ _ ha => h.comm (Q.arr_intertwines _ _ _ ha)⟩, h.unit, h.prod⟩,
    fun h => ⟨fun hf => hf g h.toIsOp, h.unit, h.prod⟩⟩

lemma holds_iff {g : Q.GLFamily} : Q.diagram.Holds (RingHom.id ℂ) g ↔ Q.IsTensorGL g :=
  Q.holds_iff_solution.trans Q.solution_iff

lemma diagram_image {ι : Type} (v : ι → V) :
    SetLike.coe (Q.diagram.image (RingHom.id ℂ) v) = Q.image v := by
  ext g
  exact exists_congr fun _ => and_congr Q.holds_iff Iff.rfl

variable {Q} {x : ∀ v, Matrix (Q.d v) (Q.d v) A}

lemma Solution.specialize (h : Q.Solution x) (σ : A →ₐ[ℂ] ℂ) :
    Q.IsTensor (fun v => (x v).map σ) := by
  have fix {m n : Type} (f : Matrix m n ℂ) : (f.map (algebraMap ℂ A)).map σ = f :=
    Matrix.ext fun _ _ => σ.commutes _
  refine ⟨⟨fun v w f hf => ?_⟩, ?_, ?_⟩
  · rw [← fix f, ← Matrix.map_mul, ← Matrix.map_mul,
      h.comm (Q.arr_intertwines _ _ _ hf)]
  · rw [h.unit]; simp
  · intro u v
    rw [← fix (Q.incl u v), ← Matrix.map_mul, h.prod, Matrix.map_mul]
    congr 1
    exact Matrix.ext fun _ _ => map_mul σ _ _

lemma Solution.isUnit (h : Q.Solution x) (hn : Q.Nondegenerate)
    (hr : Module.rank ℂ A ≤ ℵ₀) (v : V) : IsUnit (x v) :=
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  isUnit_mat_of_rank_le_aleph0 hr (fun σ => hn _ (h.specialize σ) v)

lemma Solution.mem_span (h : Q.Solution x) (hn : Q.Nondegenerate)
    (hr : Module.rank ℂ A ≤ ℵ₀)
    {ι : Type} [Finite ι] (v : ι → V) (L : A →ₗ[ℂ] ℂ) :
    (fun i => (x (v i)).map L) ∈
      Submodule.span ℂ ((fun g i => (g i).val) '' Q.image v) := by
  let g (w : V) := (h.isUnit hn hr w).unit
  have hg : Q.diagram.Holds (algebraMap ℂ A) g := Q.holds_iff_solution.mpr h
  rw [← Q.diagram_image]
  exact hg.mem_span_image v L

open scoped IsMulCommutative in
lemma Coherent.smat_solution (h : Q.Coherent) : Q.Solution h.smat where
  unit := h.smat_unit
  prod := h.smat_prod
  comm := h.smat_comm

lemma IsTensor.twistFamily {g : Q.Family} (hg : Q.IsTensor g) (σ : GalC)
    (ha : ∀ v w f, Q.arr v w f → twist σ f = f)
    (hi : ∀ v w, twist σ (Q.incl v w) = Q.incl v w) :
    Q.IsTensor (fun v => twist σ (g v)) := by
  refine ⟨⟨fun v w f hf => ?_⟩, ?_, ?_⟩
  · rw [← ha v w f hf, ← twist_matrix_mul, ← twist_matrix_mul, hg.comm v w f hf]
  · rw [hg.unit, twist_one]
  · intro u v
    rw [← hi u v, ← twist_matrix_mul, hg.prod, twist_matrix_mul]
    congr 1
    exact Matrix.ext fun _ _ => map_mul σ _ _

open scoped IsMulCommutative in
lemma span_theorem (h : Q.Coherent) (hc : Q.CountablyCovered) (hn : Q.Nondegenerate)
    (g : Q.ops) {ι : Type} [Finite ι] (v : ι → V) :
    (fun i => g.val (v i)) ∈ Submodule.span ℂ ((fun k i => (k i).val) '' Q.image v) := by
  obtain ⟨_⟩ := h.unit_unique
  have H := h.smat_solution.mem_span hn (h.rank_shiftAlg hc) v
    (h.coeff g Q.unit default default)
  simpa only [Coherent.smat_coeff, Coherent.shift_unit, Module.End.one_apply] using H

theorem assemblyStepLocalSpan : LocalSpan.{u} where
  span Q h hc hn g hg _ _ v := span_theorem h hc hn ⟨g, hg⟩ v
  zClosed Q _ _ v := by
    rw [← Q.diagram_image]
    exact Q.diagram.zClosed_image _ v
  definedOver Q K _ _ _ v ha hi := by
    rintro σ hσ _ ⟨g, hg, rfl⟩
    have hg' : Q.IsTensor (fun w => (g w).val) := hg
    exact ⟨fun w => twist σ (g w), hg'.twistFamily σ
      (fun _ _ _ h => ha _ _ _ h σ hσ) (fun _ _ => hi _ _ σ hσ), rfl⟩

end TensorQuiver
end OAI.NumberTheory.Transcendence.Groups
