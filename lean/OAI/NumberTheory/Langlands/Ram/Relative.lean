module

public import OAI.NumberTheory.Langlands.Ram.Herbrand
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.UnramPart
public import OAI.NumberTheory.Langlands.Ram.PairRestrict
import OAI.NumberTheory.Langlands.IndexTower
import OAI.Analysis.Langlands.NormedFieldIsometries

/-!
# Relative profile

We show that the number of contacts positive is the ramification
index. Thus, with contacts in base units, the relative profile on
[-1,∞) is given simply by summing clipped contacts.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands

section

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
  {M : Type} [NormedField M] [IsUltrametricDist M] [Algebra K M] [NormSMulClass K M]

variable {K L}

section

variable [IsAlgClosed M]

theorem card_pair_pos (f : L →ₐ[K] M) :
    Nat.card {g : L →ₐ[K] M // 0 < pair K f g} = ramIndex K L := by
  let E := unramPart K L
  have h (g : L →ₐ[K] M) : 0 < pair K f g ↔ embRestr E g = embRestr E f :=
    (unramPart.pair_pos _ _ _ _).trans eq_comm
  exact (Nat.card_congr <| Equiv.subtypeEquivRight h).trans
    ((fiber_card E L (embRestr E f)).trans (unramPart.finrank_above K L))

variable [FiniteDimensional K L]

lemma sum_clip_small (f : L →ₐ[K] M) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) :
    ∑ g : L →ₐ[K] M, clip (x / ramIndex K L) (pair K f g) = x := by
  classical
  let d := x / ramIndex K L
  let w (g : L →ₐ[K] M) := clip d (pair K f g)
  let P (g : L →ₐ[K] M) := 0 < pair K f g
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have hz (g) (hg : ¬ P g) : w g = 0 := by
    unfold w
    rw [le_antisymm (le_of_not_gt hg) (pair_nonneg K f g)]
    exact min_eq_right (div_nonneg h0 he.le)
  have hp (g) (hg : P g) : w g = d := by
    unfold w
    rw [← WithTop.coe_eq_coe, coe_clip, min_eq_left]
    exact le_trans (WithTop.coe_le_coe.mpr <| div_le_div_of_nonneg_right hx he.le)
      (inv_ramIndex_le_pair hg)
  change ∑ g, w g = x
  rw [← Fintype.sum_subtype_add_sum_subtype P,
    Finset.sum_eq_zero (f := fun g : {g // ¬ P g} => w g) (fun g _ => hz g g.prop), add_zero,
    Finset.sum_congr rfl (fun (g : {g // P g}) _ => hp g g.prop),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [show Nat.card {g // P g} = ramIndex K L from card_pair_pos f, nsmul_eq_mul]
  exact mul_div_cancel₀ _ he.ne'

omit [IsUltrametricDist M] in
private lemma sum_eq (f : L →ₐ[K] M) (w : WithTop ℝ → ℝ) :
    ∑ g : L →ₐ[K] AlgClosure L, w (pair K (algebraMap L (AlgClosure L)) g) =
      ∑ g : L →ₐ[K] M, w (pair K f g) := by
  let := normedAlgebraOfIsometry f.toRingHom (emb_isometry f)
  have : IsScalarTower K L M := .of_algebraMap_eq fun a => (f.commutes a).symm
  let i : AlgClosure L →ₐ[L] M := IsAlgClosed.lift
  let j (g : L →ₐ[K] AlgClosure L) := (i.restrictScalars K).comp g
  have hj : Function.Injective j := by
    intro g g' h
    have a := DFunLike.congr_fun h
    exact AlgHom.ext fun x => i.injective (a x)
  have hb : Function.Bijective j :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hj, by rw [AlgHom.card, AlgHom.card]⟩
  have he : i ∘ algebraMap L (AlgClosure L) = ⇑f := funext i.commutes
  refine Fintype.sum_equiv (Equiv.ofBijective j hb) _ _ fun g => ?_
  rw [← pair_comp_isometry _ _ _ (isometry_of_isAlgebraic i), he]; rfl

theorem relative_sum (f : L →ₐ[K] M) {x : ℝ} (hx : -1 ≤ x) :
    relative K L x + 1 =
      ∑ g : L →ₐ[K] M, clip ((x + 1) / ramIndex K L) (pair K f g) := by
  rcases le_total x 0 with h | h
  · rw [relative_of_nonpos K L h, sum_clip_small f (by linarith) (by linarith)]
  rw [relative_eq_profile, profile, finsum_eq_sum_of_fintype,
    min_eq_right h, max_eq_left h, zero_add, Finset.sum_sub_distrib,
    sum_eq f (clip _), sum_eq f (clip _), sum_clip_small f zero_le_one le_rfl,
    sub_add_cancel]

end

end

/-- Abstract clipping principle for a finite ultrametric space.
Think of u as contacts to an external point, d as internal contacts.
The sum of internally centered contacts capped at c is t. -/
private lemma clipping {ι : Type} [Fintype ι] [Nonempty ι]
    (u : ι → WithTop ℝ) (d : ι → ι → WithTop ℝ)
    (hd : ∀ i, d i i = ⊤)
    (h1 : ∀ i j, min (u i) (d i j) ≤ u j)
    (h2 : ∀ i j, min (u i) (u j) ≤ d i j)
    (c t : ℝ) (hc : ∀ i, ∑ j, clip c (d i j) = t) :
    ∑ j, clip c (u j) = clip t (∑ j, u j) ∧
      ((t : WithTop ℝ) ≤ ∑ j, u j ↔ ∃ i, (c : WithTop ℝ) ≤ u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hle (j) : u j ≤ d i j :=
    le_trans (le_min (hi j (Finset.mem_univ _)) le_rfl) (h2 i j)
  rcases le_or_gt (c : WithTop ℝ) (u i) with h | h
  · have he : ∑ j, clip c (u j) = t := by
      rw [← hc i]
      refine Finset.sum_congr rfl fun j _ => le_antisymm (clip_mono le_rfl (hle j)) ?_
      rw [← WithTop.coe_le_coe, coe_clip, coe_clip]
      exact le_min (min_le_left ..) (le_trans (min_le_min h le_rfl) (h1 i j))
    have hs : (t : WithTop ℝ) ≤ ∑ j, u j := by
      rw [← he, WithTop.coe_sum]
      exact Finset.sum_le_sum fun j _ => by rw [coe_clip]; exact min_le_right ..
    exact ⟨by rw [he, ← WithTop.coe_eq_coe, coe_clip, min_eq_left hs],
      iff_of_true hs ⟨i, h⟩⟩
  · have hlt (j) : u j < c := lt_of_le_of_lt (hi j (Finset.mem_univ _)) h
    have he : ((∑ j, clip c (u j) : ℝ) : WithTop ℝ) = ∑ j, u j := by
      rw [WithTop.coe_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [coe_clip, min_eq_right (hlt j).le]
    have hs : ∑ j, u j < (t : WithTop ℝ) := by
      rw [← he, ← hc i, WithTop.coe_lt_coe]
      refine Finset.sum_lt_sum (fun j _ => clip_mono le_rfl (hle j)) ⟨i, Finset.mem_univ _, ?_⟩
      rw [hd, clip_top, ← WithTop.coe_lt_coe, coe_clip, min_eq_right h.le]
      exact h
    exact ⟨by rw [← WithTop.coe_eq_coe, he, coe_clip, min_eq_right hs.le],
      iff_of_false hs.not_ge (by rintro ⟨j, hj⟩; exact (hlt j).not_ge hj)⟩

lemma clip_scale_div {e : ℕ} (he : 0 < e) (x : ℝ) (d : WithTop ℝ) :
    clip x (e • d) / e = clip (x / e) d := by
  have hp : (0 : ℝ) < e := by exact_mod_cast he
  cases d with
  | top =>
    cases e with
    | zero => contradiction
    | succ => rw [succ_nsmul, WithTop.add_top, clip_top, clip_top]
  | coe d =>
    rw [← WithTop.coe_nsmul, nsmul_eq_mul, clip_coe, clip_coe,
      ← min_div_div_right hp.le, mul_div_cancel_left₀ _ hp.ne']

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

variable {K}
variable {M : Type} [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra K M] [NormSMulClass K M]
  [Algebra L M] [NormSMulClass L M] [IsScalarTower K L M]
variable {N : Type} [NormedField N] [IsUltrametricDist N]
  [Algebra K N] [NormSMulClass K N]
variable [IsAlgClosed N]

lemma clipped_fiber (f : M →ₐ[K] N) (i : L →ₐ[K] N) [Fintype (Fiber L M i)]
    {x : ℝ} (hx : -1 ≤ x) :
    let c := (x + 1) / ramIndex K M
    let t := (relative L M x + 1) / ramIndex K L
    ∑ g : Fiber L M i, clip c (pair K f g.val) =
      clip t (pair K (embRestr L f) i) ∧
    ((t : WithTop ℝ) ≤ pair K (embRestr L f) i ↔
      ∃ g : Fiber L M i, (c : WithTop ℝ) ≤ pair K f g.val) := by
  have := LocalFld.finiteDimensional L M
  have : Nonempty (Fiber L M i) := (Nat.card_pos_iff.mp
    (by rw [fiber_card]; exact Module.finrank_pos)).1
  intro c t
  rw [← pair_fiber]
  let d (g h : Fiber L M i) := pair K g.val h.val
  have h2 (g h : Fiber L M i) :
      min (pair K f g.val) (pair K f h.val) ≤ d g h := by
    rw [pair_comm _ f g.val]
    exact min_le_pair ..
  refine clipping _ d (fun _ => pair_self ..) (fun _ _ => min_le_pair ..) h2 c t ?_
  let := normedAlgebraOfIsometry i.toRingHom (emb_isometry i)
  have : IsScalarTower K L N := .of_algebraMap_eq fun a => (i.commutes a).symm
  let e : (M →ₐ[L] N) ≃ Fiber L M i := fiberEquiv K L M N
  intro g
  obtain ⟨u, rfl⟩ := e.surjective g
  symm
  unfold t
  rw [relative_sum u hx, div_eq_mul_inv, Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ fun v => ?_
  rw [← div_eq_mul_inv, pair_extension K u v, clip_scale_div (ramIndex_pos K L)]
  have : (x + 1) / ramIndex L M / ramIndex K L = c := by
    unfold c
    rw [div_div, mul_comm, ← Nat.cast_mul, ramIndex_mul]
  rw [this]
  rfl

variable (K M)

theorem relative_trans (x : ℝ) :
    relative K M x = relative K L (relative L M x) := by
  classical
  rcases le_total 0 x with h | h
  · have hx : -1 ≤ x := by linarith
    have hy : -1 ≤ relative L M x :=
      (relative_of_nonpos L M (by norm_num : (-1 : ℝ) ≤ 0)).symm.trans_le
        ((relative L M).monotone hx)
    have := LocalFld.finiteDimensional K L
    have := LocalFld.finiteDimensional K M
    let f : M →ₐ[K] AlgClosure K := IsAlgClosed.lift
    apply add_right_cancel (b := (1 : ℝ))
    rw [relative_sum f hx, relative_sum (embRestr L f) hy,
      ← Fintype.sum_fiberwise (embRestr L)]
    exact Finset.sum_congr rfl fun i _ => (clipped_fiber L f i hx).1
  · rw [relative_of_nonpos K M h, relative_of_nonpos L M h, relative_of_nonpos K L h]

lemma absolute_eq (p : ℕ) [Fact p.Prime] [A : Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K] :
    absolute K = relative ℚ_[p] K := by
  have : (resChar K).val = p := by rw [resChar_extension ℚ_[p] K, resChar_padic]
  subst p
  have e : A = (resAlgebra K).toAlgebra := Algebra.algebra_ext _ _ <|
    DFunLike.congr_fun (algebraMap_padic _ K (norm_resChar K))
  subst A
  rfl

theorem phi_relative : phi K L = relative K L := by
  let p := (resChar K).val
  let : NormedAlgebra ℚ_[p] K := resAlgebra K
  let := compNormedAlgebra ℚ_[p] K L
  have : IsScalarTower ℚ_[p] K L := .of_algebraMap_eq fun _ ↦ rfl
  ext x
  rw [phi, absolute_eq L p, absolute_eq K p, OrderIso.trans_apply,
    relative_trans ℚ_[p] K L, OrderIso.symm_apply_apply]

end OAI.NumberTheory.Langlands.Ram
