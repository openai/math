module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Weight bases
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

/-- Joint weights on a family of elements. -/
def weights (X : FRep k G) (a : I → G) : Set (I → k) :=
  {χ | ∃ v : X, v ≠ 0 ∧ ∀ i, X.ρ (a i) v = χ i • v}

/-- A simultaneous eigenbasis. -/
def Diag (X : FRep k G) (a : I → G) (b : Basis J k X) (w : J → I → k) : Prop :=
  ∀ j i, X.ρ (a i) (b j) = w j i • b j

def Supports (X : FRep k G) (a : I → G) (P : (I → k) → Prop) : Prop :=
  ∃ (J : Type) (b : Basis J k X) (w : J → I → k), Diag X a b w ∧ ∀ j, P (w j)

def Split (X : FRep k G) (a : I → G) := Supports X a fun _ => True

theorem supports_of_span (h : ⊤ ≤ Submodule.span k
    {v : X | ∃ χ, P χ ∧ ∀ i, X.ρ (a i) v = χ i • v}) : Supports X a P := by
  let b := Basis.ofSpan h
  have aux : ∀ j, ∃ χ, P χ ∧ ∀ i, X.ρ (a i) (b j) = χ i • b j :=
    fun j => Basis.ofSpan_subset h ⟨j,rfl⟩
  choose w p e using aux
  exact ⟨_,b,w,e,p⟩

variable {b : Basis J k X} {w : J → I → k}

theorem Diag.mem (h : Diag X a b w) (j : J) : w j ∈ weights X a :=
  ⟨_,b.ne_zero j,h j⟩

theorem Diag.coord (h : Diag X a b w) (v : X) (i : I) (j : J) :
    b.coord j (X.ρ (a i) v) = w j i * b.coord j v := by
  classical
  have e : b.coord j ∘ₗ X.ρ (a i) = w j i • b.coord j := by
    refine b.ext fun l => ?_
    rw [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply]
    change _ • b.repr _ _ = _ • b.repr _ _
    rw [Basis.repr_self_apply]
    split
    · subst l; rfl
    · simp
  exact LinearMap.congr_fun e v

theorem Diag.ident (h : Diag X a b w) {v : X} {j} (hv : b.coord j v ≠ 0)
    {i z} (e : X.ρ (a i) v = z • v) : w j i = z := by
  have t := (h.coord v i j).symm
  rw [e,map_smul,smul_eq_mul] at t
  exact mul_right_cancel₀ hv t

theorem exists_coord (b : Basis J k X) {v : X} (hv : v ≠ 0) : ∃ j, b.coord j v ≠ 0 := by
  by_contra! e
  refine hv (b.repr.injective ?_)
  rw [map_zero]
  ext j
  exact e j

theorem Diag.weights_eq (h : Diag X a b w) : weights X a = Set.range w := by
  refine Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr h.mem)
  rintro χ ⟨v,hv,e⟩
  obtain ⟨j,hj⟩ := exists_coord b hv
  exact ⟨j,funext fun i => h.ident hj (e i)⟩

theorem Diag.split (h : Diag X a b w) : Split X a := ⟨_,b,w,h,fun _ => trivial⟩

theorem Split.finite (h : Split X a) : (weights X a).Finite := by
  obtain ⟨J,b,w,h,_⟩ := h
  rw [h.weights_eq]
  have := Module.Finite.finite_basis b
  exact Set.finite_range w

theorem Diag.char_pow (h : Diag X a b w) [Fintype J] (i : I) (n : ℕ) :
    X.char (a i ^ n) = ∑ j, w j i ^ n := by
  have e (j : J) : X.ρ (a i ^ n) (b j) = w j i ^ n • b j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']
  classical
  rw [char, LinearMap.trace_eq_matrix_trace k b]
  simp [Matrix.trace, LinearMap.toMatrix_apply, e, -map_pow]
