module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Domain.Spec
import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball.Dimension
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Residue fields of strict affinoid algebras

Maximal ideals are realized by points valued in finite normed extensions.
Their spectral size is the norm of the evaluated element. Algebra maps of
strict affinoids are automatically continuous.
-/

noncomputable section
universe u v

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Domain
open Topology
open TateAlgebra (T)

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  {A B : Aff K}

public lemma Aff.cont_iff {S : Type*} [TopologicalSpace S] {f : A.R → S} :
    Continuous f ↔ Continuous (f ∘ Ideal.Quotient.mkₐ K A.rel) :=
  (QuotientAddGroup.isQuotientMap_mk A.rel.toAddSubgroup).continuous_iff

variable [CompleteSpace K]

public lemma residue (m : Ideal A.R) (hm : m.IsMaximal) :
    FiniteDimensional K (A.R ⧸ m) :=
  Ball.finite_max _ (Ideal.Quotient.mkₐ_surjective K _) m hm

private lemma Aff.tests : TateAlgebra.TestsContinuous.{v} K A.R :=
  fun _ _ _ _ f l => cont_iff.mpr
    (T.testsContinuous _ (f.comp (Ideal.Quotient.mkₐ K A.rel)) l)

section Point

variable {E : Type*} [NormedField E] [NormedAlgebra K E]
    [FiniteDimensional K E] (q : A.R →ₐ[K] E)

omit [CompleteSpace K] in
public lemma maximal_ker : (RingHom.ker q).IsMaximal := by
  refine TateAlgebra.W.max_ker (φ := q.toRingHom) (.of_comp_finite
    (f := algebraMap K A.R) ?_) (by infer_instance)
  rw [show q.toRingHom.comp (algebraMap K _) = algebraMap K E from RingHom.ext q.commutes]
  exact RingHom.finite_algebraMap.mpr inferInstance

public lemma continuous_point : Continuous q := by
  let b := Module.finBasis K E
  have : Continuous (fun x => ∑ i, b.coord i (q x) • b i) :=
    continuous_finsetSum _ (fun i _ => (Aff.tests _ q _).smul continuous_const)
  simpa using this

public lemma size_ker (x : A.R) : size (RingHom.ker q) x = ‖q x‖ := by
  have := maximal_ker q
  let := Ideal.Quotient.field (RingHom.ker q)
  let f := Ideal.Quotient.liftₐ (RingHom.ker q) q (fun _ => id)
  change _ = ‖f (Ideal.Quotient.mk _ x)‖
  rw [NormedAlgebra.norm_eq_spectralNorm K, spectralNorm, minpoly.algHom_eq f f.injective]
  rfl

end Point

/-- Testing at a maximal ideal by a finite-extension-valued point. -/
public lemma realize (m : Ideal A.R) (hm : m.IsMaximal) :
    ∃ (E : Type u) (_ : NontriviallyNormedField E) (_ : NormedAlgebra K E)
      (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : FiniteDimensional K E) (q : A.R →ₐ[K] E),
      RingHom.ker q = m ∧ Function.Surjective q := by
  obtain ⟨E, _, _, _, q, ker, surj⟩ : ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
      (_ : FiniteDimensional K L) (q : A.R →ₐ[K] L),
      RingHom.ker q = m ∧ Function.Surjective q :=
    ⟨_, Ideal.Quotient.field m, inferInstance, residue m hm,
      Ideal.Quotient.mkₐ K m, Ideal.mk_ker, Ideal.Quotient.mkₐ_surjective K m⟩
  let := spectralNorm.nontriviallyNormedField K E
  let := spectralNorm.normedAlgebra K E
  exact ⟨E, inferInstance, inferInstance, .of_normedAlgebra K,
    FiniteDimensional.complete K E, inferInstance, q, ker, surj⟩

public lemma size_realization (m : Ideal A.R) (hm : m.IsMaximal) :
    SizeRealization A m := by
  obtain ⟨_, _, _, _, _, _, q, rfl, surj⟩ := realize m hm
  exact ⟨_, inferInstance, inferInstance, inferInstance, q, rfl, surj, size_ker q⟩

public lemma maximal_comap (f : A.R →ₐ[K] B.R) (n : Ideal B.R) (hn : n.IsMaximal) :
    (Ideal.comap f n).IsMaximal := by
  obtain ⟨_, _, _, _, _, _, q, rfl, -⟩ := realize n hn
  exact maximal_ker (q.comp f)

public lemma size_comap (f : A.R →ₐ[K] B.R) (n : Ideal B.R) (hn : n.IsMaximal) (x : A.R) :
    size (Ideal.comap f n) x = size n (f x) := by
  obtain ⟨_, _, _, _, _, _, q, rfl, -⟩ := realize n hn
  rw [size_ker]
  exact size_ker (q.comp f) _

public lemma size_smul (m : Ideal A.R) (hm : m.IsMaximal) (c : K) (x : A.R) :
    size m (c • x) = ‖c‖ * size m x := by
  obtain ⟨_, _, _, _, _, _, q, rfl, -⟩ := realize m hm
  rw [size_ker, map_smul, norm_smul, size_ker]

public lemma size_pow (m : Ideal A.R) (hm : m.IsMaximal) (x : A.R) (n : ℕ) :
    size m (x ^ n) = size m x ^ n := by
  obtain ⟨_, _, _, _, _, _, q, rfl, -⟩ := realize m hm
  rw [size_ker, map_pow, norm_pow, size_ker]

public lemma size_nonneg (m : Ideal A.R) (hm : m.IsMaximal) (x : A.R) :
    0 ≤ size m x := by
  obtain ⟨_, _, _, _, _, _, q, rfl, -⟩ := realize m hm
  rw [size_ker]
  exact norm_nonneg _

public lemma isUnit_of_size (x : A.R)
    (h : ∀ m : Ideal A.R, m.IsMaximal → size m x ≠ 0) : IsUnit x := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra ne
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨_, _, _, _, _, _, q, rfl, -⟩ := realize m hm
  apply h _ hm
  rw [size_ker, norm_eq_zero]
  exact (Ideal.span_singleton_le_iff_mem _).mp le

public lemma size_le (m : Ideal A.R) (hm : m.IsMaximal) (x : A.R) :
    size m x ≤ ‖x‖ := by
  obtain ⟨E, _, _, _, _, _, q, rfl, -⟩ := realize m hm
  rw [size_ker]
  exact contraction_of_isPowMul (f := q.toRingHom) (fun _ _ _ => norm_pow ..)
    (ContinuousLinearMap.bound (⟨q.toLinearMap, continuous_point q⟩ : A.R →L[K] E)) x

public lemma coord_bound (m : Ideal A.R) (hm : m.IsMaximal) (i : A.vars) :
    size m (A.coord i) ≤ 1 :=
  (size_le m hm _).trans ((Ideal.Quotient.norm_mk_le _ _).trans (T.norm_X _).le)

/-- K-valued points are exactly zeros. -/
public lemma rational (q : A.R →ₐ[K] K) :
    ∃! x : Point A.vars K, x ∈ Zeros A.rel ∧ Represents A q x := by
  let x : Point A.vars K := ⟨q ∘ A.coord, fun i =>
    (size_ker q (A.coord i)).symm.trans_le (coord_bound _ (maximal_ker q) i)⟩
  have e : q.comp (Ideal.Quotient.mkₐ K A.rel) = x.eval :=
    AlgHom.ext <| T.map_unique _ _ (Aff.cont_iff.mp (continuous_point q)) x.continuous_eval
      (fun i => (x.eval_X i).symm)
  refine ⟨x, ⟨?_, fun _ => rfl, DFunLike.congr_fun e⟩, ?_⟩
  · intro f hf
    change x.eval f = 0
    rw [← e]
    change q (Ideal.Quotient.mk _ f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · rintro y ⟨-, h, -⟩
    exact Subtype.ext (funext fun i => (h i).symm)

public lemma eval (x : Point A.vars K) (hx : x ∈ Zeros A.rel) :
    ∃! q, Represents A q x :=
  ⟨Ideal.Quotient.liftₐ _ x.eval (fun _ h => hx h),
    ⟨x.eval_X, fun _ => rfl⟩, fun _ h =>
    Ideal.Quotient.algHom_ext _ (AlgHom.ext h.2)⟩

-- The quotient norm inherits the ultrametric inequality.
omit [CompleteSpace K] in
public lemma Aff.ultra (A : Aff K) : IsUltrametricDist A.R := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  apply le_of_forall_gt_imp_ge_of_dense
  intro r h
  obtain ⟨a, rfl, ha⟩ := QuotientAddGroup.norm_lt_iff.mp (max_lt_iff.mp h).1
  obtain ⟨b, rfl, hb⟩ := QuotientAddGroup.norm_lt_iff.mp (max_lt_iff.mp h).2
  exact (Ideal.Quotient.norm_mk_le A.rel (a + b)).trans
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_lt ha hb).le)

variable {ι : Type} [Finite ι]

public lemma Aff.closed (A : Aff K) : IsClosed (A.rel : Set (Ball A.vars K)) :=
  Ball.isClosed_ideal _

attribute [local instance] Aff.closed

public lemma Aff.continuous_ball (f : Ball ι K →ₐ[K] A.R) : Continuous f := by
  refine f.toLinearMap.continuous_of_seq_closed_graph fun _ x y hx hy => ?_
  refine TateAlgebra.finite_test residue (fun p l => ?_)
  exact tendsto_nhds_unique
    (((Aff.tests _ p l).tendsto y).comp hy)
    (((T.testsContinuous _ (p.comp f) l).tendsto x).comp hx)

public lemma Aff.continuous (f : B.R →ₐ[K] A.R) : Continuous f :=
  Aff.cont_iff.mpr (Aff.continuous_ball (f.comp (Ideal.Quotient.mkₐ K B.rel)))

public lemma Aff.unique_ball {f g : Ball ι K →ₐ[K] A.R}
    (h : ∀ i, f (T.X i) = g (T.X i)) : f = g :=
  AlgHom.ext (T.map_unique _ _ (Aff.continuous_ball _) (Aff.continuous_ball _) h)

public lemma Aff.unique {f g : B.R →ₐ[K] A.R}
    (h : ∀ i, f (B.coord i) = g (B.coord i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (Aff.unique_ball h)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Domain
