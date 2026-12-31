module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Petal
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Simple pair trace

Trace detects cross terms between distinct simple ideals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open scoped RealInnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Group A] [TopologicalSpace A]
  [LieAlgebra.IsSimple ℝ (LieAlg A)]

open Module.End in
/-- Invariant symmetric forms on a compact simple algebra. -/
lemma form_scalar [IsCompactLie A] (F : LieAlg A → LieAlg A →ₗ[ℝ] ℝ)
    (s : ∀ x y, F x y = F y x)
    (h : ∀ x y z, F ⁅x,y⁆ z = F x ⁅y,z⁆) :
    ∃ c : ℝ, ∀ x y, F x y = c * ⟪x,y⟫ := by
  let e := InnerProductSpace.toDual ℝ (LieAlg A)
  let f x := e.symm (F x).toContinuousLinearMap
  have k x y : ⟪f x,y⟫ = F y x :=
    (DFunLike.congr_fun (e.apply_symm_apply (F x).toContinuousLinearMap) y).trans (s x y)
  let T : LieAlg A →ₗ[ℝ] LieAlg A := {
    toFun := f
    map_add' x y := ext_inner_right ℝ (fun z => by rw [k,map_add,inner_add_left,k,k])
    map_smul' r x := ext_inner_right ℝ (fun z => by
      rw [k,map_smul,real_inner_smul_left,k]; rfl) }
  have t x y : ⟪T x,y⟫ = F x y := (k x y).trans (s y x)
  have sy : T.IsSymmetric := fun x y => by rw [t,s,← t,real_inner_comm]
  have ad x y : T ⁅x,y⁆ = ⁅T x,y⁆ :=
    ext_inner_right ℝ (fun z => by rw [t,h,LieAlg.inner_lie,t])
  have : ∃ c, eigenspace T c ≠ ⊥ := by
    by_contra! n
    have := sy.subsingleton_of_no_eigenvalue_finiteDimensional n
    obtain ⟨a,b,n⟩ := exists_bracket (LieAlg A)
    exact n (Subsingleton.elim ..)
  obtain ⟨c,n⟩ := this
  have st : Stable (eigenspace T c) := by
    intro x y hy
    rw [mem_eigenspace_iff, ← lie_skew,map_neg,ad,mem_eigenspace_iff.mp hy,
      smul_lie,smul_neg]
  refine ⟨c,fun x y => ?_⟩
  have hx : x ∈ eigenspace T c := by rw [st.simple.resolve_left n]; trivial
  rw [← t, mem_eigenspace_iff.mp hx, real_inner_smul_left]

variable {M : Type} [Ring M] [Algebra ℝ M]
variable {τ : M →ₗ[ℝ] ℝ} {m : M}

def Cyclic (τ : M →ₗ[ℝ] ℝ) : Prop := ∀ a b, τ (a*b) = τ (b*a)

lemma Cyclic.rotate (h : Cyclic τ) {x} (k : Commute x m) (y) :
    τ (x*y*m) = τ (y*x*m) := by rw [mul_assoc,h,mul_assoc,← k.eq,mul_assoc]

lemma Cyclic.one (h : Cyclic τ) (D : LieAlg A →ₗ⁅ℝ⁆ M)
    (k : ∀ x, Commute (D x) m) (x) : τ (D x*m) = 0 := by
  refine brackets_span (LinearMap.ker ((τ.comp (LinearMap.mulRight ℝ m)).comp
    D.toLinearMap)) (fun y z => ?_) x
  change τ (D _ * m) = 0
  rw [D.map_lie,LieRing.of_associative_ring_bracket,sub_mul,map_sub,h.rotate (k y),sub_self]

variable [IsCompactLie A]

lemma Cyclic.pair (h : Cyclic τ) (D : LieAlg A →ₗ⁅ℝ⁆ M)
    (k : ∀ x, Commute (D x) m) :
    ∃ c : ℝ, ∀ x y, τ (D x * D y * m) = c * ⟪x,y⟫ := by
  refine form_scalar (fun x => (τ.comp (LinearMap.mulRight ℝ m)).comp
    ((LinearMap.mulLeft ℝ (D x)).comp D.toLinearMap))
    (fun x y => h.rotate (k x) (D y)) (fun x y z => ?_)
  change τ (D _ * D z * m) = τ (D x * D _ * m)
  rw [D.map_lie,D.map_lie, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket,sub_mul,mul_sub,sub_mul,sub_mul,map_sub,map_sub,
    mul_assoc (D y), h.rotate (k y)]
  simp only [mul_assoc]

variable {G B : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
variable (D : LieAlg G →ₗ⁅ℝ⁆ M) (p : Petal G A)

omit [IsCompactLie A] [LieAlgebra.IsSimple ℝ (LieAlg A)] in
lemma Petal.commutes {z} (hz : p.down z = 0) (x) : Commute (D (p.up x)) (D z) :=
  sub_eq_zero.mp (by rw [← LieRing.of_associative_ring_bracket, ← D.map_lie,
    p.commute x hz,map_zero])

lemma Cyclic.pair_scale (h : Cyclic τ) (E : LieAlg A →ₗ⁅ℝ⁆ M)
    (k : ∀ x, Commute (E x) m) (x y u) :
    τ (E x * E y * m) * ⟪u,u⟫ = τ (E u * E u * m) * ⟪x,y⟫ := by
  obtain ⟨_,e⟩ := h.pair E k
  rw [e,e]
  ring

omit [IsCompactLie A] in
lemma Cyclic.peel (h : Cyclic τ) (k : ∀ x, Commute (D (p.up x)) m) (x z) :
    τ (D (p.up x) * D z * m) =
    τ (D (p.up x) * D (p.up (p.down z)) * m) := by
  have hw : p.down (z-p.up (p.down z)) = 0 := by rw [map_sub,p.down_up,sub_self]
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, ← map_sub, mul_assoc]
  exact h.one (D.comp p.up) (fun y => (p.commutes D hw y).mul_right (k y)) x

variable [Group B] [TopologicalSpace B] [IsCompactLie B]
  [LieAlgebra.IsSimple ℝ (LieAlg B)] (q : Petal G B)

/-- Fourth trace against two distinct petal derivatives kills pure
terms and detects precisely the mixed term. Scaled version. -/
lemma Cyclic.cross (h : Cyclic τ) (n : p.bed ≠ q.bed) (x y z u v) :
    τ (D (p.up x) * (D z * D z) * D (q.up y)) * ⟪u,u⟫ * ⟪v,v⟫ =
    (2 * τ (D (q.up v)*D (q.up v)*(D (p.up u)*D (p.up u)))) *
      (⟪x,p.down z⟫ * ⟪y,q.down z⟫) := by
  let a := p.down z
  let w := z-p.up a
  have hw : p.down w = 0 := by rw [map_sub,p.down_up]; exact sub_self _
  have d : q.down w = q.down z := by rw [map_sub,q.separate p n.symm,sub_zero]
  let P := D.comp p.up
  let Q := D.comp q.up
  change τ (P x * (D z * D z) * Q y) * _ * _ =
    (2 * τ (Q v*Q v*(P u*P u))) * (⟪x,a⟫ * ⟪y,q.down z⟫)
  have pq i j : Commute (P i) (Q j) := p.commutes D (p.separate q n j) i
  have pw i : Commute (P i) (D w) := p.commutes D hw i
  have peel : τ (P x * (D z * D z) * Q y) =
      2 * τ (P x * P a * (D w * Q y)) := by
    have e : D z = P a + D w :=
      (congrArg D (show z = p.up a + w by unfold w; abel)).trans (map_add ..)
    have pp : τ (P x * (P a*P a) * Q y) = 0 := by
      rw [h]
      exact h.one Q (fun i => (pq x i).symm.mul_right
        ((pq a i).symm.mul_right (pq a i).symm)) y
    have ww : τ (P x * (D w*D w) * Q y) = 0 := by
      rw [mul_assoc]
      exact h.one P (fun i => ((pw i).mul_right (pw i)).mul_right (pq i y)) x
    rw [e,add_mul,mul_add (P a),mul_add (D w),← (pw a).eq]
    simp only [mul_add,add_mul,map_add,pp,ww,zero_add,add_zero]
    simp only [mul_assoc,two_mul]
  have U j := (pq u j).symm.mul_right (pq u j).symm
  have rev : τ (P u * P u * (D w * Q y)) =
      τ (Q y * Q (q.down z) * (P u * P u)) := by
    have move := ((pw u).symm.mul_right (pw u).symm).eq
    rw [← mul_assoc,h,← move,← mul_assoc,← d]
    exact h.peel D q U y w
  rw [peel,mul_assoc 2 _ (inner ..), h.pair_scale P (fun i => (pw i).mul_right (pq i y)),
    rev,mul_assoc 2 _ (inner ..), mul_right_comm _ (inner _ x _),
    h.pair_scale Q U]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
