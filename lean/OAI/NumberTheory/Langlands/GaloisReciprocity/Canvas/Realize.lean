module

public import OAI.NumberTheory.Langlands.CompactUnitary

/-!
# Real coordinates

Linear algebra for CM calibration. For a unitary representation τ, obtain
real Euclidean coordinates v(g) in which the dot product reads the real
character, and any left translate of an appropriate family of vectors
is a uniformly well-conditioned basis. Done on a prescribed subgroup.
Also rigid-motion and Gram-realization lemmas used for the infinity orbits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Matrix
open scoped ComplexConjugate

open scoped RealInnerProductSpace

section Gram

variable {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma gram_patch {x : ι → E} {y : ι → F}
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ (S : Submodule ℝ E) (L : S →ₗᵢ[ℝ] F), ∀ i, ∃ s : S, s.1 = x i ∧ L s = y i := by
  let r i := (x i, y i)
  let R := Submodule.span ℝ (Set.range r)
  let p := (LinearMap.fst ℝ E F).comp R.subtype
  let q := (LinearMap.snd ℝ E F).comp R.subtype
  have hpq (s t : R) : ⟪p s, p t⟫ = ⟪q s, q t⟫ := by
    refine Submodule.span_induction₂
      (p := fun a b _ _ => ⟪a.1, b.1⟫ = ⟪a.2, b.2⟫) ?_ ?_ ?_ ?_ ?_ ?_ ?_ s.2 t.2
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact h i j
    · simp
    · simp
    all_goals intros; simp_all only [Prod.fst_add, Prod.snd_add, inner_add_left,
      inner_add_right, Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_right]
  have pinj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have hq : q s = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), ← hpq, hs, inner_zero_left]
    exact Subtype.ext (Prod.ext hs hq)
  let e := LinearEquiv.ofInjective p pinj
  let l := q.comp e.symm.toLinearMap
  have hl : ∀ a b, ⟪l a, l b⟫ = ⟪a, b⟫ := by
    intro a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    change ⟪q (e.symm (e a)), q (e.symm (e b))⟫ = ⟪p a, p b⟫
    rw [e.symm_apply_apply, e.symm_apply_apply, hpq]
  refine ⟨_, l.isometryOfInner hl, fun i => ?_⟩
  let a : R := ⟨r i, Submodule.subset_span (Set.mem_range_self _)⟩
  refine ⟨e a, rfl, ?_⟩
  change q (e.symm (e a)) = _
  rw [e.symm_apply_apply]
  rfl

lemma gram_linear {x : ι → E} {y : ι → F}
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ L : E →ₗ[ℝ] F, ∀ i, L (x i) = y i := by
  obtain ⟨S, l, hl⟩ := gram_patch h
  obtain ⟨L, hL⟩ := l.toLinearMap.exists_extend
  refine ⟨L, fun i => ?_⟩
  obtain ⟨s, hx, hy⟩ := hl i
  rw [← hx, ← hy]
  exact DFunLike.congr_fun hL s

lemma gram_rotate [FiniteDimensional ℝ E] {x y : ι → E}
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ L : E →ₗᵢ[ℝ] E, ∀ i, L (x i) = y i := by
  obtain ⟨S, l, hl⟩ := gram_patch h
  refine ⟨l.extend, fun i => ?_⟩
  obtain ⟨s, hx, hy⟩ := hl i
  rw [← hx, l.extend_apply, hy]

end Gram

open Module

variable {r : ℕ}

abbrev Point (r : ℕ) := EuclideanSpace ℝ (Fin r)

lemma inner_point (x y : Point r) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma nab_basis {ι : Type} (x : ι → Point r) (h : Submodule.span ℝ (Set.range x) = ⊤) :
    ∃ (a : Fin r → ι) (d : Fin r → Point r),
      ∀ i j, ⟪d i, x (a j)⟫ = if i = j then 1 else 0 := by
  let b := Basis.ofSpan h.ge
  let e := b.indexEquiv (EuclideanSpace.basisFun _ _).toBasis
  have ha (j : Fin r) : ∃ i, x i = b (e.symm j) :=
    Basis.ofSpan_subset h.ge (Set.mem_range_self _)
  choose a ha using ha
  refine ⟨a, fun i => (InnerProductSpace.toDual ℝ _).symm
    (b.coord (e.symm i)).toContinuousLinearMap, fun i j => ?_⟩
  classical
  rw [InnerProductSpace.toDual_symm_apply, ha]
  change b.coord _ _ = _
  rw [Basis.coord_apply, Basis.repr_self_apply]
  simp [eq_comm]

private lemma frame_basis {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : ι → E) :
    ∃ (r : ℕ) (f : E →ₗ[ℝ] Point r) (a : Fin r → ι) (d : Fin r → Point r),
      (∀ i j, ⟪f (x i), f (x j)⟫ = ⟪x i, x j⟫) ∧
      ∀ i j, ⟪d i, f (x (a j))⟫ = if i = j then 1 else 0 := by
  let S := Submodule.span ℝ (Set.range x)
  let e := (stdOrthonormalBasis ℝ S).repr
  obtain ⟨f, hf⟩ := e.toLinearIsometry.toLinearMap.exists_extend
  have hfe (s : S) : f s = e s := DFunLike.congr_fun hf s
  have hx (i) : x i ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hs : Submodule.span ℝ (Set.range (f ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span]
    apply top_unique
    intro y _
    obtain ⟨s, rfl⟩ := e.surjective y
    exact ⟨_, s.property, hfe s⟩
  obtain ⟨a, d, hd⟩ := nab_basis _ hs
  refine ⟨_, f, a, d, ?_, hd⟩
  intro i j
  let t i : S := ⟨x i, hx i⟩
  change ⟪f (t i), f (t j)⟫ = ⟪t i, t j⟫
  rw [hfe, hfe, e.inner_map_map]

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Linear projection and real coordinates of matrix values. -/
structure Outline (τ : URep G) (D : Subgroup G) where
  r : ℕ
  f : Matrix (Fin τ.dim) (Fin τ.dim) ℂ →ₗ[ℝ] Point r
  dot {x y} : x ∈ D → y ∈ D →
    ⟪f (τ.ρ x), f (τ.ρ y)⟫ = (τ.char (x⁻¹ * y)).re
  root : Fin r → D
  dual : Fin r → Point r
  eq (i j) : ⟪dual i, f (τ.ρ (root j))⟫ = if i = j then 1 else 0

private def flatten (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ]
    EuclideanSpace ℂ (Fin n × Fin n) where
  toFun M := WithLp.toLp 2 fun i => M i.2 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma complex_gram {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = (∑ i, conj (x i) * y i).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Complex.inner, mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
instance (τ : URep G) (D : Subgroup G) : Nonempty (Outline τ D) := by
  obtain ⟨r, f, a, d, hf, hd⟩ := frame_basis (fun x : D => flatten _ (τ.ρ x))
  refine ⟨⟨r, f.comp (flatten _), ?_, a, d, hd⟩⟩
  intro x y hx hy
  refine (hf ⟨x, hx⟩ ⟨y, hy⟩).trans ?_
  simp only [flatten, LinearMap.coe_mk, AddHom.coe_mk, URep.char, map_mul, τ.ρ_inv]
  rw [complex_gram, Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply]

namespace Outline

variable {τ : URep G} {D : Subgroup G} (V : Outline τ D)

def v (g : G) := V.f (τ.ρ g)

lemma dot_v {x y} (hx : x ∈ D) (hy : y ∈ D) :
    ⟪V.v x, V.v y⟫ = (τ.char (x⁻¹ * y)).re := V.dot hx hy

lemma norm_v {x} (hx : x ∈ D) : ‖V.v x‖ = Real.sqrt τ.dim := by
  rw [norm_eq_sqrt_real_inner, V.dot_v hx hx]
  simp [URep.char]

lemma pos (hτ : 0 < τ.dim) : 0 < V.r := by
  by_contra! h
  have hz : V.v 1 = 0 := by ext i; exact False.elim (not_lt_of_ge h (Nat.zero_le _ |>.trans_lt i.isLt))
  have hpos : 0 < ‖V.v 1‖ := by rw [V.norm_v D.one_mem]; positivity
  simp [hz] at hpos

lemma coord_bound (p : Point r) (i : Fin r) : |p i| ≤ ‖p‖ :=
  PiLp.norm_apply_le p i

lemma rotated_dual {x} (hx : x ∈ D) :
    ∃ d : Fin V.r → Point V.r,
      (∀ i, ‖d i‖ = ‖V.dual i‖) ∧
      ∀ i j, ⟪d i, V.v (x * V.root j)⟫ = if i = j then 1 else 0 := by
  let v (g : D) := V.v g
  let v' (g : D) := V.v (x * g)
  obtain ⟨L, hL⟩ := gram_rotate (x := v) (y := v') (fun g h => by
    rw [dot_v _ g.2 h.2, dot_v _ (D.mul_mem hx g.2) (D.mul_mem hx h.2)]
    simp [mul_assoc])
  refine ⟨fun i => L (V.dual i), fun _ => L.norm_map _, fun i j => ?_⟩
  change ⟪_, v' (V.root j)⟫ = _
  rw [← hL, L.inner_map_map]
  exact V.eq _ _

end Outline
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
