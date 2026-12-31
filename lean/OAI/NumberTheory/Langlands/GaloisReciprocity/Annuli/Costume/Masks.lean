module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Matrix

/-!
# Tagged coordinates

Adapting two thermal tags, with a precise factorization through the palette
(thus isolating the gain from cancellation at each Hodge label).

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

attribute [local instance] matrix_ultra

variable {I : Type} [Fintype I] [DecidableEq I] {W L : Type} [NormedField L] [IsUltrametricDist L]

lemma pack (w : I → W) (x : I → L) :
    ∃ A : Change I L, Safe A ∧ Block w A ∧
      let z := A⁻¹.val *ᵥ x
      (∀ i j, w i = w j → z i ≠ 0 → z j ≠ 0 → i = j) ∧
      (∀ i, x i = 0 → z i = 0) ∧
      ∀ y : I → L, (∀ i, x i = 0 ∨ y i = 0) → y ᵥ* A.val = y := by
  classical
  -- Pick one column of maximal norm per block
  have pk : ∀ t : Set.range w, ∃ i, w i = t.val ∧ ∀ j, w j = t.val → ‖x j‖ ≤ ‖x i‖ := by
    rintro ⟨_, j, rfl⟩
    let s := Finset.univ.filter fun k => w k = w j
    obtain ⟨i, hi, h⟩ := s.exists_max_image (fun k => ‖x k‖) ⟨j, by simp [s]⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2, fun j e => h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)⟩
  choose u hu hx using pk
  let p (i : I) := u ⟨_, Set.mem_range_self i⟩
  have wi i : w (p i) = w i := hu _
  have xi i : ‖x i‖ ≤ ‖x (p i)‖ := hx _ i rfl
  have pc i j (e : w i = w j) : p i = p j := congrArg u (Subtype.ext e)
  have id i : p (p i) = p i := pc _ _ (wi i)
  let N : Matrix I I L := of fun i j =>
    if j = p i ∧ p i ≠ i then x i / x j else 0
  have sq0 : N * N = 0 := by
    ext i j
    rw [mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [N, of_apply]
    split
    · next e =>
      obtain ⟨rfl, _⟩ := e
      simp [id]
    · rw [zero_mul]
  have bound : ‖N‖ ≤ 1 := by
    refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
    simp only [N, of_apply]
    split
    · next e =>
      rw [norm_div, e.1]
      exact div_le_one_of_le₀ (xi i) (norm_nonneg _)
    · simp
  let A : Change I L :=
    ⟨1 + N, 1 - N, by rw [mul_sub, mul_one, add_mul, one_mul, sq0, add_zero, add_sub_cancel_right],
      by rw [sub_mul, one_mul, mul_add, mul_one, sq0, add_zero, add_sub_cancel_right]⟩
  have proj i : (A⁻¹.val *ᵥ x) i = if p i = i then x i else 0 := by
    change ((1 - N) *ᵥ x) i = _
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    change x i - ∑ j, N i j * x j = _
    rw [Finset.sum_eq_single_of_mem (p i) (Finset.mem_univ _) (by
      intro j _ e; simp [N, e])]
    by_cases e : p i = i
    · simp [N, e]
    by_cases h : x (p i) = 0
    · have g : x i = 0 := norm_le_zero_iff.mp (by simpa only [h, norm_zero] using xi i)
      rw [h, mul_zero, g]; simp
    simp [N, e, h]
  refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le norm_id bound)
  · change ‖1 - N‖ ≤ _
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le norm_id ((norm_neg N).trans_le bound))
  · have r i j (e : w i ≠ w j) : N i j = 0 := by
      have : j ≠ p i := fun h => e ((wi i).symm.trans (congrArg w h.symm))
      simp [N, this]
    constructor <;> intro i j e
    · rw [show A.val = 1 + N from rfl, Matrix.add_apply, r _ _ e, add_zero]
      exact one_apply_ne (e.imp (congrArg w))
    · rw [show A⁻¹.val = 1 - N from rfl, Matrix.sub_apply, r _ _ e, sub_zero]
      exact one_apply_ne (e.imp (congrArg w))
  · intro i j e
    rw [proj, proj]
    split
    · split
      · rename_i h k
        exact fun _ _ => h.symm.trans ((pc _ _ e).trans k)
      · simp
    · simp
  · intro i h; rw [proj, h, ite_self]
  · intro y h
    change y ᵥ* (1 + N) = y
    have e : y ᵥ* N = 0 := by
      funext j
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases h i with hx | hy
      · simp [N, hx]
      · rw [hy, zero_mul]
    rw [vecMul_add, e, vecMul_one, add_zero]

variable [DecidableEq W]

/-- Tag cancellation at each color. -/
def Cancel (w : I → W) (x y : I → L) : Prop :=
  ∀ t : W, y ⬝ᵥ (fun i => if w i = t then x i else 0) = 0

omit [IsUltrametricDist L] in
lemma Cancel.block {w : I → W} {x y : I → L} (h : Cancel w x y)
    {A : Change I L} (b : Block w A) :
    Cancel w (A⁻¹.val *ᵥ x) (y ᵥ* A.val) := by
  intro t
  let z := A⁻¹.val *ᵥ x
  suffices e : A.val *ᵥ (fun i => if w i = t then z i else 0) =
      (fun i => if w i = t then x i else 0) by
    rw [←dotProduct_mulVec, e]; exact h t
  funext i
  split
  · next e =>
      have eq : A.val *ᵥ z = x := by unfold z; rw [mulVec_mulVec, A.mul_inv, one_mulVec]
      refine Eq.trans ?_ (congrFun eq i)
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      split
      · rfl
      · next k => rw [b.front i j (fun t => k (t.symm.trans e)), zero_mul, zero_mul]
  · next e =>
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only
      split
      · next k => rw [b.front i j (k.symm ▸ e), zero_mul]
      · rw [mul_zero]

lemma separate {w : I → W} {x y : I → L} (h : Cancel w x y) :
    ∃ A : Change I L, Safe A ∧ Block w A ∧
      ∀ i, (A⁻¹.val *ᵥ x) i = 0 ∨ (y ᵥ* A.val) i = 0 := by
  obtain ⟨A, s, b, p, _⟩ := pack w x
  refine ⟨A, s, b, fun i => ?_⟩
  apply or_iff_not_imp_left.mpr
  intro ne
  have e := h.block b (w i)
  rw [dotProduct, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left rfl] at e
  · exact (mul_eq_zero.mp e).resolve_right ne
  · intro j _ ji
    split
    · next k =>
        exact mul_eq_zero.mpr (Or.inr (by_contra fun nz => ji (p j i k nz ne)))
    · rw [mul_zero]

/-- Coordinate marker. -/
def Solo (x : I → L) (i : I) : Prop :=
  ‖x i‖ = 1 ∧ ∀ j, j ≠ i → x j = 0

lemma pick (w : I → Bool) (x : I → L) (hx : ‖x‖ = 1)
    (c : Bool) (hc : ∀ i, x i ≠ 0 → w i = c) :
    ∃ (A : Change I L) (i : I), Safe A ∧ Block w A ∧ Solo (A⁻¹.val *ᵥ x) i ∧ w i = c ∧
      ∀ y : I → L, (∀ j, y j ≠ 0 → w j ≠ c) → y ᵥ* A.val = y := by
  obtain ⟨A, s, b, p, q, r⟩ := pack w x
  let z := A⁻¹.val *ᵥ x
  have hz : ‖z‖ = 1 := (s.inv.mv x).trans hx
  have nz : ∃ i, z i ≠ 0 := by
    by_contra! h
    rw [show z = 0 from funext h, norm_zero] at hz
    exact zero_ne_one hz
  have tint i (h : z i ≠ 0) := hc i (fun e => h (q i e))
  obtain ⟨i, hi⟩ := nz
  have one j (e : j ≠ i) : z j = 0 := by
    by_contra ne
    exact e (p j i ((tint j ne).trans (tint i hi).symm) ne hi)
  refine ⟨A, i, s, b, ⟨?_, one⟩, tint i hi, fun y hy => r y (fun j => ?_)⟩
  · have e : z = Pi.single i (z i) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [one j h, h]
    rwa [e, Pi.norm_single] at hz
  · exact or_iff_not_imp_left.mpr fun ne => by_contra fun h => hy j h (hc j ne)

lemma adapt {w : I → Bool} {x y : I → L} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (cx : ∀ i, x i ≠ 0 → w i = true)
    (cy : ∀ i, y i ≠ 0 → w i = false) :
    ∃ (A : Change I L) (i j : I), Safe A ∧ Block w A ∧ Solo (A⁻¹.val *ᵥ x) i ∧
      Solo (y ᵥ* A.val) j ∧ w i = true ∧ w j = false := by
  obtain ⟨A, i, sa, ba, ha, hi, ea⟩ := pick _ _ hx _ cx
  obtain ⟨B, j, sb, bb, hb, hj, eb⟩ := pick _ _ hy _ cy
  refine ⟨A * tr B⁻¹, i, j, sa.mul sb.inv.tr, ba.mul bb.inv.tr, ?_, ?_, hi, hj⟩
  · change Solo ((B.valᵀ * A⁻¹.val) *ᵥ x) i
    rw [←mulVec_mulVec, mulVec_transpose, eb]
    · exact ha
    · intro l h
      obtain rfl : l = i := by_contra fun ne => h (ha.2 _ ne)
      simp [hi]
  · change Solo (y ᵥ* (A.val * B⁻¹.valᵀ)) j
    rw [←vecMul_vecMul, ea, vecMul_transpose]
    · exact hb
    · intro l h; simp [cy l h]

/-- Tagged coordinates; in sharp mode precise factorization controlling
the palette needed for tube estimates. `cold` is the negative signal,
`hot` positive. `full` sends tagged coordinates to input coordinates.
Palette true labels the cold side. Ignored in ordinary mode. -/
structure Mask (I : Type) [Fintype I] [DecidableEq I] (L : Type) [Semiring L] where
  full : Change I L
  cold : I
  hot : I
  palette : I → Bool

namespace Mask

variable (t : Mask I L)

structure Valid (x y : I → L) (sharp : Bool) (w : I → W) : Prop where
  safe : Safe t.full
  hidden : Solo (t.full⁻¹.val *ᵥ x) t.cold
  exposed : Solo (y ᵥ* t.full.val) t.hot
  negative : t.palette t.cold = true
  positive : t.palette t.hot = false
  factor : sharp = true → ∃ A B, Safe A ∧ Safe B ∧ Block w A ∧ Block t.palette B ∧ t.full = A * B

lemma exists_valid {w : I → W} {x y : I → L} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : y ⬝ᵥ x = 0) (sharp : Bool) (k : sharp = true → Cancel w x y) :
    ∃ t : Mask I L, t.Valid x y sharp w := by
  classical
  have key : ∃ A : Change I L, Safe A ∧ (sharp = true → Block w A) ∧
      ∀ i, (A⁻¹.val *ᵥ x) i = 0 ∨ (y ᵥ* A.val) i = 0 := by
    by_cases s : sharp = true
    · obtain ⟨A, a, b, c⟩ := separate (k s)
      exact ⟨A, a, fun _ => b, c⟩
    · have q : Cancel (fun _ => ()) x y := by rintro ⟨⟩; simpa using h
      obtain ⟨A, a, _, c⟩ := separate q
      exact ⟨A, a, fun e => (s e).elim, c⟩
  obtain ⟨A, a, b, c⟩ := key
  let v i := decide ((A⁻¹.val *ᵥ x) i ≠ 0)
  obtain ⟨B, i, j, s, t, u, z, e, f⟩ := adapt (w:=v) ((a.inv.mv _).trans hx) ((a.vm _).trans hy)
    (fun _ h => decide_eq_true h)
    (fun l h => decide_eq_false (not_not.mpr ((c l).resolve_right h)))
  refine ⟨⟨A * B, i, j, v⟩, a.mul s, ?_, ?_, e, f, fun hs => ⟨A, B, a, s, b hs, t, rfl⟩⟩
  · rw [mulVec_mulVec] at u; exact u
  · rw [vecMul_vecMul] at z; exact z

end Mask

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume
