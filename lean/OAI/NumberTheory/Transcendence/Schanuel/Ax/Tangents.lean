module

public import OAI.NumberTheory.Transcendence.Schanuel.Ax.Residue

import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import Mathlib.RingTheory.Derivation.Lie
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # A tangential Ax-type lemma

In a field with derivation D, the discrepancy of D gives a single vector.
Suppose this vector lies in a plane spanned by D-constant directions.
If some multiplicative coordinate moves, then

    (that plane) + (discrepancy image on all derivations)

contains a nonzero integral vector in the translation coordinates
(outside the `2πi` coordinate). The point is that the same sum with derivations
relative to D-constants descends to constants. So the residue
argument applies.

For primitive counterexamples, by minimality this forces full spanning!
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open OAI.NumberTheory.Transcendence.Groups

variable {ι F : Type} [Field F] [CharZero F]

private theorem diff_dot [Fintype ι] (D : Derivation ℚ F F) (c x : ι → F) :
    D (c ⬝ᵥ x) = c ⬝ᵥ (D ∘ x) + (D ∘ c) ⬝ᵥ x := by
  simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, Function.comp_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x i)]

-- A D-stable subspace can be tested by D-constant rows alone. If m were
-- outside S, we'd have ⟨c,m⟩=1 for some c orthogonal to S. Minimizing support
-- forces Dc=0 (otherwise eliminate an entry by adding a multiple of Dc).
private theorem descend [Fintype ι] (D : Derivation ℚ F F)
    (S : Submodule F (ι → F)) (hS : ∀ x ∈ S, D ∘ x ∈ S)
    (m : ι → F) (hm : D ∘ m = 0)
    (h : ∀ c ∈ dotPerp S, (∀ i, D (c i) = 0) → c ⬝ᵥ m = 0) :
    m ∈ S := by
  classical
  rw [← dotPerp_dotPerp S, mem_dotPerp]
  intro b hb
  rw [dotProduct_comm]
  by_contra he
  let support (c : ι → F) := Finset.univ.filter (fun i => c i ≠ 0)
  have ex : ∃ n, ∃ c ∈ dotPerp S, c ⬝ᵥ m = 1 ∧ (support c).card = n :=
    ⟨_, _, (dotPerp S).smul_mem ((b ⬝ᵥ m)⁻¹) hb,
      by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ he], rfl⟩
  obtain ⟨c, hc, hc1, hcs⟩ := Nat.find_spec ex
  refine one_ne_zero (hc1.symm.trans (h c hc ?_))
  have hd : D ∘ c ∈ dotPerp S := by
    rw [mem_dotPerp]
    intro x hx
    have := diff_dot D c x
    rw [mem_dotPerp.mp hc _ hx, mem_dotPerp.mp hc _ (hS x hx), map_zero, zero_add] at this
    exact this.symm
  have hd0 : (D ∘ c) ⬝ᵥ m = 0 := by
    simpa [hm, hc1] using (diff_dot D c m).symm
  intro i
  by_contra hi
  let c' := c - (c i / D (c i)) • (D ∘ c)
  have lt : (support c').card < Nat.find ex := by
    rw [← hcs]
    apply Finset.card_lt_card
    constructor
    · intro j
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      contrapose!
      intro hj
      simp [c', hj]
    · have hci : c i ≠ 0 := fun z => hi (by rw [z, map_zero])
      exact fun h => by simpa [support, c', hi] using h (show i ∈ support c by simpa [support])
  exact Nat.find_min ex lt ⟨c', sub_mem hc ((dotPerp S).smul_mem _ hd),
    by dsimp only [c']; rw [sub_dotProduct, hc1, smul_dotProduct, hd0, smul_zero, sub_zero],
    rfl⟩

private theorem closed (y z : ι → F) (D E : Derivation ℚ F F) :
    D ∘ disc y z E = disc y z ⁅D, E⁆ + E ∘ disc y z D := by
  funext i
  -- Use product rule on dy / y; the Hessian-like term is symmetric.
  simp only [Function.comp_apply, Pi.add_apply, disc_apply, map_sub, div_eq_mul_inv,
    Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

private theorem stable (D : Derivation ℚ F F)
    {s : Set (ι → F)} (h : ∀ x ∈ s, D ∘ x ∈ Submodule.span F s) :
    ∀ x ∈ Submodule.span F s, D ∘ x ∈ Submodule.span F s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [show D ∘ (0 : ι → F) = 0 from funext fun _ => map_zero D]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [show D ∘ (x + y) = D ∘ x + D ∘ y from funext fun _ => map_add ..]
    exact add_mem hx hy
  | smul c x hx h =>
    rw [show D ∘ (c • x) = c • (D ∘ x) + (D c) • x by
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
        Pi.add_apply]
      rw [mul_comm (D c)]]
    exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)

private theorem integral_vector [Fintype ι] (y z : ι → F)
    (D : Derivation ℚ F F) {J : Type} (v : J → ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (i : ι) (hi : D (y i) ≠ 0) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      (fun j => (m j : F)) ∈ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
  let C := {a | D a = 0}
  let L := IntermediateField.adjoin ℚ C
  obtain ⟨m, hmi, hm0, hm⟩ := residue L y z i (fun h =>
    hi (FieldDerivation.deriv_zero_of_isAlgebraic_adjoin h (fun _ ha => ha)))
  refine ⟨m, hmi, hm0, ?_⟩
  let r := {E : Derivation ℚ F F | ∀ a ∈ C, E a = 0}
  let S := Submodule.span F (disc y z '' r ∪ Set.range v)
  have hrel E (hE : E ∈ r) : disc y z E ∈ S := Submodule.subset_span (.inl ⟨E, hE, rfl⟩)
  have hp : Submodule.span F (Set.range v) ≤ S := Submodule.span_mono Set.subset_union_right
  have leS : S ≤ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
    unfold S
    rw [Submodule.span_union]
    apply sup_le_sup ?_ le_rfl
    exact Submodule.span_le.mpr (Set.image_subset_range ..)
  apply leS
  apply descend D
  · -- Lie derivative: discrepancy forms are closed.
    apply stable
    rintro _ (⟨E, hE, rfl⟩ | ⟨k, rfl⟩)
    · rw [closed]
      apply add_mem
      · apply hrel
        intro a ha
        rw [Derivation.commutator_apply, hE a ha, show D a = 0 from ha, map_zero, map_zero,
          sub_self]
      · apply hp
        refine stable E ?_ _ hd
        rintro _ ⟨k, rfl⟩
        rw [show E ∘ v k = 0 from funext fun j => hE _ (hc k j)]
        exact zero_mem _
    · rw [show D ∘ v k = 0 from funext fun j => hc k j]
      exact zero_mem _
  · ext
    simp
  · -- Test against constant rows by residue.
    intro c hc hc'
    apply hm c (fun j => IntermediateField.subset_adjoin ℚ C (hc' j))
    intro E hE
    apply mem_dotPerp.mp hc
    exact hrel E (fun a ha => hE a (IntermediateField.subset_adjoin ℚ C ha))

variable {E : Type} [Field E] [CharZero E]

/-- Surjectivity modulo a plane, invariant under embeddings: descend by linear
projection, ascend by extending derivations. -/
public theorem disc_cover_map_iff [Finite ι] {J : Type} [Finite J]
    (y z : ι → F) (v : J → ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
          Submodule.span E (Set.range (fun j => f ∘ v j)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  classical
  let := Fintype.ofFinite J
  constructor
  · intro h
    apply top_unique
    intro x _
    have : f ∘ x ∈ _ := h.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨D, rfl⟩, _, hs, hx⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    let := f.toAlgebra
    obtain ⟨p, hp⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr f.injective)
    obtain ⟨d, -, hd⟩ := project y z D p
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨d, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨p ∘ c, rfl⟩, ?_⟩
    funext i
    have hx' : p (f (x i)) = x i := DFunLike.congr_fun hp _
    rw [← hx', ← Function.comp_apply (f := f), ← hx, Pi.add_apply, Pi.add_apply, map_add,
      ← hd]
    apply congrArg (_ + ·)
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p (c j) * v j i = p (c j * algebraMap F E (v j i))
    rw [mul_comm (c j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro h
    apply top_unique
    rw [← (Pi.basisFun E ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply, show (Pi.single i 1 : ι → E) = f ∘ Pi.single i 1 by
      ext; simp [Pi.single_apply, apply_ite f]]
    have : Pi.single i 1 ∈ _ := h.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨d, rfl⟩, _, hs, hx⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    obtain ⟨D, hD⟩ := prolong d f
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨D, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨f ∘ c, rfl⟩, ?_⟩
    rw [← hx]
    ext
    simp [disc_apply, hD, Finset.sum_apply]

public theorem disc_range_map_iff [Finite ι]
    (y z : ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) = ⊤ ↔
      LinearMap.range (disc y z) = ⊤ := by
  simpa using disc_cover_map_iff y z (J := Unit) (fun _ => 0) f

@[expose] public section

/-- Primitivity coming from minimality of the counterexample. -/
structure Primitive (y z : Option ι → F) : Prop where
  one : y none = 1
  bad : LinearMap.range (disc y z) ≠ ⊤
  fills (m : Option ι → ℤ) (hz : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤

end

public theorem primitive_map_iff [Finite ι]
    (y z : Option ι → F) (f : F →+* E) :
    Primitive (f ∘ y) (f ∘ z) ↔ Primitive y z := by
  have ho : (f ∘ y) none = 1 ↔ y none = 1 := by
    rw [Function.comp_apply, ← f.injective.eq_iff, map_one]
  have hb := not_congr (disc_range_map_iff y z f)
  have hf (m : Option ι → ℤ) :
      LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ E ∙ (fun i => (m i : E)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤ := by
    simpa [Function.comp_def] using
      disc_cover_map_iff y z (fun _ : Unit => fun i => (m i : F)) f
  exact ⟨fun h => ⟨ho.mp h.one, hb.mp h.bad, fun m h₀ h₁ => (hf m).mp (h.fills m h₀ h₁)⟩,
    fun h => ⟨ho.mpr h.one, hb.mpr h.bad, fun m h₀ h₁ => (hf m).mpr (h.fills m h₀ h₁)⟩⟩

namespace Primitive

variable [Fintype ι] {y z : Option ι → F}

public theorem ax (h : Primitive y z)
    (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (hm : ∃ i, D (y i) ≠ 0) :
    LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨m, hmi, hm0, hm⟩ := integral_vector y z D v hc hd i hi
  apply top_unique
  rw [← h.fills m (hm0 _ h.one) (fun e => hmi (congrFun e i))]
  exact sup_le le_sup_left (Submodule.span_singleton_le_iff_mem .. |>.mpr hm)

public theorem injective (h : Primitive y z)
    (hgen : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Function.Injective (disc y z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  have hy (i) : D (y i) = 0 := by
    by_contra hi
    apply h.bad
    simpa using h.ax D (fun _ : Unit => 0) (by simp) (by rw [hD]; exact zero_mem _) ⟨i, hi⟩
  ext a
  apply FieldDerivation.deriv_zero_of_isAlgebraic_adjoin (s := Set.range y ∪ Set.range z)
  · rw [hgen]
    exact isAlgebraic_algebraMap (A := F) (R := (⊤ : IntermediateField ℚ F)) ⟨a, trivial⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hy i
    · simpa [disc_apply, hy] using congrFun hD i

public theorem finrank (h : Primitive y z) :
    Module.finrank F (LinearMap.range (disc y z)) = Fintype.card ι := by
  classical
  have upper := Submodule.finrank_lt h.bad
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at upper
  refine le_antisymm (by omega) ?_
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr hι =>
    obtain ⟨i⟩ := hι
    let m : Option ι → ℤ := Pi.single (some i) 1
    have hm : m ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (disc y z)) (F ∙ fun j => (m j : F))
    have hv : (fun j => (m j : F)) ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    rw [h.fills m (by simp [m]) hm, finrank_span_singleton hv,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hd
    omega

end Primitive

end OAI.NumberTheory.Transcendence.Schanuel.Ax
