module

public import OAI.Yamabe.AntiSelfDual.Gram

namespace OAI

/-!
# The zeroth order Weitzenböck action for the anti-self-dual symbol

This file computes the algebraic curvature term for a diagonal curvature
operator and flat twist. A unit sectional curvature acts
* on source: orthogonal projection onto the two directions of the plane;
* on target: under Clifford identification by either plane direction,
  projection complementary to that source projection.

We specialize to tensor sums
* of all planes (round): 3 on source, 4 on self-dual and 0 on scalar;
* of only plane 01 times a scalar (cigar): projects to components 01 on
  source and to last two self-dual coordinates (transverse to the first
  self-dual direction) on target — times that scalar.

We also provide a useful intertwining property: the projections obtained for
plane 01 commute with any infinitesimal rotation in plane 01 (and twist).
-/

set_option autoImplicit false
public noncomputable section
open scoped RealInnerProductSpace
namespace Yamabe.AntiSelfDual.Curvature
open Monopole Manifolds

-- Semiconcrete notation throughout
local notation "I" => Fin 4
local notation "e" => Rn.basis 4

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Coordinate-axis projection on one-forms. -/
def p (i : I) : Source W →L[ℝ] Source W :=
  (flat (e i)).comp (div (e i))

private theorem p_eq (i : I) (a : Source W) :
    p i a = flat (e i) (a (e i)) := by
  simp only [p, ContinuousLinearMap.comp_apply, div_apply]

/-- Infinitesimal rotation effect on one-forms, for the generator sending
e_j to e_i (when i and j distinct). -/
def rot (i j : I) (a : Source W) : Source W :=
  flat (e i) (a (e j)) - flat (e j) (a (e i))

theorem rot_apply (i j : I) (a : Source W) (v : E4) :
    rot i j a v = v i • a (e j) - v j • a (e i) := by
  simp [rot]

/-- Specification of an infinitesimal element acting by κ times rotation
generator on plane ij, and by U on the twist. We state the consequences for
the induced actions A,B. We only need the target action in composition with
Clifford multiplication by e_i, which suffices by surjectivity. -/
structure Plane (i j : I) (κ : ℝ) (U : W →L[ℝ] W)
    (A : Source W →L[ℝ] Source W) (B : Target W →L[ℝ] Target W) : Prop where
  diagonal : i = j → κ = 0
  source (a) : A a = κ • rot i j a + U.comp a
  target (a) : B (symbol (e i) a) = symbol (e i) (A a) - κ • symbol (e j) a

/-! ### Single plane -/

private theorem symbol_flat_diag (i : I) (w : W) :
    symbol (e i) (flat (e i) w) = (0,w) := by
  rw [symbol_flat, (e).norm_eq_one, one_pow, one_smul]

private theorem J_skew (k : Fin 3) (x y : E4) :
    ⟪y, complexStructure k x⟫ = -⟪x, complexStructure k y⟫ := by
  rw [eq_neg_iff_add_eq_zero]
  simpa [inner_add_left, inner_add_right, add_comm] using inner_complexStructure_right (x + y) k

private theorem symbol_flat_skew {i j : I} (h : i ≠ j) (w : W) :
    symbol (e i) (flat (e j) w) = -symbol (e j) (flat (e i) w) := by
  ext k
  · simp only [Prod.fst_neg, DualityComponents.neg_apply, symbol_fst, flat_apply]
    rw [J_skew, neg_smul]
  · simp [h, h.symm]

private theorem dual_symbol_basis (i : I) (a : Source W) :
    dual (e i) (symbol (e i) a) = -a := by
  rw [dual_symbol, (e).norm_eq_one, one_pow, one_smul]

private theorem esurj (i : I) :
    Function.Surjective (symbol (W := W) (e i)) :=
  symbol_surjective ((e).orthonormal.ne_zero i)

private theorem source_rot {i j : I} (h : i ≠ j) (a : Source W) :
    dual (e i) (symbol (e j) (rot i j a)) = p i a + p j a := by
  rw [rot, map_sub, symbol_flat_skew h.symm, symbol_flat_diag, map_sub, map_neg,
    dual_symbol_basis, neg_neg, dual_snd, grad_eq, sub_neg_eq_add, p_eq, p_eq, add_comm]

private theorem source_rot_smul {i j : I} {κ : ℝ} (h : i = j → κ = 0) (a : Source W) :
    dual (e i) (symbol (e j) (κ • rot i j a)) = κ • (p i a + p j a) := by
  rw [map_smul, map_smul]
  obtain hij | hij := eq_or_ne i j
  · rw [h hij, zero_smul, zero_smul]
  rw [source_rot hij]

namespace Plane
variable {i j : I} {κ : ℝ} {A : Source W →L[ℝ] Source W} {B : Target W →L[ℝ] Target W}
variable (h : Plane i j κ 0 A B)
include h

private theorem source_eq (a : Source W) : A a = κ • rot i j a := by
  rw [h.source]; simp

private theorem source_term (a : Source W) :
    dual (e i) (symbol (e j) (A a)) = κ • (p i a + p j a) := by
  rw [h.source_eq, source_rot_smul h.diagonal]

private theorem target_term (a : Source W) :
    symbol (e i) (dual (e j) (B (symbol (e i) a))) =
      symbol (e i) (κ • (a - (p i a + p j a))) := by
  have hr : A a = -(κ • rot j i a) := by
    rw [h.source_eq, ← smul_neg, rot, rot, neg_sub]
  rw [h.target, map_sub, map_smul, dual_symbol_basis, hr, map_neg, map_neg,
    source_rot_smul (fun hji => h.diagonal hji.symm), add_comm (p j a), smul_neg,
    neg_sub_neg, smul_sub]

end Plane

variable {A : I → I → Source W →L[ℝ] Source W} {B : I → I → Target W →L[ℝ] Target W}

/-! ### Round curvature -/

section Round

/-- Diagonal curvature operator with all sectional curvatures 1. -/
@[expose] def roundK (i j : I) : ℝ := if i = j then 0 else 1

private theorem round_sum {E : Type} [AddCommGroup E] [Module ℝ E]
    (i : I) (f : I → E) :
    ∑ j, roundK i j • f j = (∑ j, f j) - f i := by
  have key (j : I) : roundK i j • f j = f j - (if i = j then f j else 0) := by
    unfold roundK; split <;> simp
  simp [key, Finset.sum_sub_distrib]

private theorem sum_p (a : Source W) : ∑ i, p i a = a := by
  simpa only [p_eq] using sum_flat a

private theorem sum_source (i : I) (a : Source W) :
    ∑ j, roundK i j • (p i a + p j a) = a + (p i a + p i a) := by
  rw [round_sum, Finset.sum_add_distrib, sum_p, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  abel

private theorem sum_target (i : I) (a : Source W) :
    ∑ j, roundK i j • (a - (p i a + p j a)) = (a - p i a) + (a - p i a) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sum_source, round_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  abel

variable (h : ∀ i j, Plane i j (roundK i j) 0 (A i j) (B i j))
include h

theorem round_source (a : Source W) :
    (1 / 2 : ℝ) • (∑ i, ∑ j, dual (e i) (symbol (e j) (A i j a))) = (3 : ℝ) • a := by
  simp only [(h _ _).source_term, sum_source]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_p,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

theorem round_target (b : Target W) :
    (1 / 2 : ℝ) • (∑ i, ∑ j, symbol (e i) (dual (e j) (B i j b))) =
      (4 : ℝ) • ((b.1,0) : Target W) := by
  have row (i : I) :
      ∑ j, symbol (e i) (dual (e j) (B i j b)) = (b.1,0) + (b.1,0) := by
    obtain ⟨a, rfl⟩ := esurj i b
    simp only [(h _ _).target_term, ← map_sum, sum_target]
    rw [map_add, map_sub, p_eq, symbol_flat_diag]
    congr 1 <;> ext <;> simp
  simp only [row, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

end Round

/-! ### Plane 01 -/

/-- Projection to components 0 and 1. -/
def sourceP : Source W →L[ℝ] Source W := p 0 + p 1

theorem sourceP_apply (a : Source W) (v : E4) :
    sourceP a v = v 0 • a (e 0) + v 1 • a (e 1) := by
  simp [sourceP, p_eq]

/-- Projection to self-dual components 1 and 2 (last two). -/
def targetP : Target W →L[ℝ] Target W :=
  let Q : DualityComponents W →L[ℝ] DualityComponents W :=
    ContinuousLinearMap.id ℝ (DualityComponents W) - (DualityComponents.single 0).comp (DualityComponents.proj (E := W) 0)
  (Q.comp (ContinuousLinearMap.fst ℝ (DualityComponents W) W)).prod 0

theorem targetP_fst (b : Target W) (k : Fin 3) :
    (targetP b).1 k = if k = 0 then 0 else b.1 k := by
  by_cases h : k = 0 <;> simp [targetP, h]

theorem targetP_snd (b : Target W) :
    (targetP b).2 = 0 := by simp [targetP]

private theorem J_10 :
    complexStructure 0 (e 1) = -e 0 := by
  ext k
  fin_cases k <;> simp [complexStructure_zero]

private theorem J_plane_coords {i : I} (hi : i = 0 ∨ i = 1)
    {k : Fin 3} (hk : k ≠ 0) :
    complexStructure k (e i) 0 = 0 ∧ complexStructure k (e i) 1 = 0 := by
  rcases hi with rfl | rfl <;>
    fin_cases k <;> first | contradiction | simp [complexStructure_one, complexStructure_two]

/-- The complementary projections correspond by either Clifford direction. -/
private theorem complementary {i : I} (hi : i = 0 ∨ i = 1) (a : Source W) :
    targetP (symbol (e i) a) = symbol (e i) (a - sourceP a) := by
  ext k
  · rw [targetP_fst, symbol_fst, symbol_fst, sub_apply, sourceP_apply]
    split
    · rename_i hk
      subst k
      rcases hi with rfl | rfl
      · rw [complexStructure_e0]; simp
      · rw [J_10]; simp
    · rename_i hk
      rw [(J_plane_coords hi hk).1, (J_plane_coords hi hk).2,
        zero_smul, zero_smul, zero_add, sub_zero]
  · rw [targetP_snd, symbol_snd, sub_apply, sourceP_apply]
    rcases hi with rfl | rfl <;> simp

theorem sourceP_sq (g : Gram W) (a : Source W) :
    sourceGram g a (sourceP a) = sourceGram g (sourceP a) (sourceP a) := by
  have formula (x y : Source W) :
      sourceGram g x (sourceP y) = g (x (e 0)) (y (e 0)) + g (x (e 1)) (y (e 1)) := by
    simp [sourceP, p_eq]
  simp [formula, sourceP_apply]

theorem targetP_sq (g : Gram W) (b : Target W) :
    targetGram g b (targetP b) = targetGram g (targetP b) (targetP b) := by
  simp only [targetGram_apply, selfDualGram_apply, targetP_snd, targetP_fst, map_zero, add_zero]
  exact Finset.sum_congr rfl fun k _ => by split <;> simp

namespace Plane
variable {κ : ℝ} {U : W →L[ℝ] W}
  {S : Source W →L[ℝ] Source W} {T : Target W →L[ℝ] Target W}
variable (h : Plane 0 1 κ U S T)
include h

theorem comm_sourceP (a : Source W) : S (sourceP a) = sourceP (S a) := by
  rw [h.source, h.source]
  ext v
  simp [rot_apply, sourceP_apply, smul_add, smul_sub]
  module

theorem comm_targetP (b : Target W) : T (targetP b) = targetP (T b) := by
  obtain ⟨a, rfl⟩ := esurj 0 b
  rw [complementary (.inl rfl), h.target, h.target, map_sub targetP, map_smul targetP,
    complementary (.inl rfl), complementary (.inr rfl), map_sub S, h.comm_sourceP]

end Plane

section Cigar

/-- Diagonal curvature operator supported on plane 01. -/
@[expose] def cigarK (κ : ℝ) (i j : I) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then κ else 0

private theorem cigarK_sum {E : Type} [AddCommGroup E] [Module ℝ E] (κ : ℝ) (x : E) :
    (1 / 2 : ℝ) • (∑ i, ∑ j, cigarK κ i j • x) = κ • x := by
  simp [Fin.sum_univ_four, cigarK]
  module

private theorem cigarP {i j : I} {κ : ℝ} (h : cigarK κ i j ≠ 0) (a : Source W) :
    p i a + p j a = sourceP a ∧ (i = 0 ∨ i = 1) := by
  unfold cigarK at h
  split at h
  · rename_i hij
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [sourceP, add_comm]
  · contradiction

variable {κ : ℝ}
variable (h : ∀ i j, Plane i j (cigarK κ i j) 0 (A i j) (B i j))
include h

theorem cigar_source (a : Source W) :
    (1 / 2 : ℝ) • (∑ i, ∑ j, dual (e i) (symbol (e j) (A i j a))) =
      κ • sourceP a := by
  rw [← cigarK_sum κ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(h i j).source_term]
  obtain hz | hn := eq_or_ne (cigarK κ i j) 0
  · rw [hz, zero_smul, zero_smul]
  · rw [(cigarP hn a).1]

theorem cigar_target (b : Target W) :
    (1 / 2 : ℝ) • (∑ i, ∑ j, symbol (e i) (dual (e j) (B i j b))) =
      κ • targetP b := by
  rw [← cigarK_sum κ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨a, rfl⟩ := esurj i b
  rw [(h i j).target_term, map_smul]
  obtain hz | hn := eq_or_ne (cigarK κ i j) 0
  · rw [hz, zero_smul, zero_smul]
  · rw [(cigarP hn a).1, complementary (cigarP hn a).2]

end Cigar

end Yamabe.AntiSelfDual.Curvature

end

end OAI
