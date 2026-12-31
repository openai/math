module

public import OAI.ArithmeticGeometry.Langlands.PairStair
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.StairClosure
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Support by the staircase

Choose pages at the coarse layout using the staircase theorem. The landing
bound controls every local reading after adding the staircase slope plus a
positive multiple of the (common) target. Apply the prefix estimate and let
that multiple go to infinity.
-/

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands
open Panel _root_.Filter Topology

private theorem lean_support [PrefixAPI]
    {Ω : Type} [Finite Ω] [Nonempty Ω] {C D : Ac.{0}}
    [Abel C] [Measured C] [LengthComplete C] [Abel D] [Measured D] [LengthComplete D] {X : C}
    (P : Panel Ω C D) {η A δ : ℝ}
    {ι ι₀ : Type} [Fintype ι] [Finite ι₀] {κ : ι → Type} [∀ i, Finite (κ i)]
    {σ : ι₀ → Type} [∀ j, Fintype (σ j)]
    {L : Layout X ι₀} {M : ∀ i, Layout X (κ i)} {f : ∀ i, κ i → ι₀}
    (p : ∀ j, Page Ω (σ j))
    (y : ∀ j, σ j → ℝ)
    (r : ι → ∀ j, σ j → ℝ)
    (s : ∀ j, σ j → ℝ)
    {x : ∀ i, κ i → BookPoint Ω}
    (hη : 0 < η) (hδ : 0 ≤ δ)
    (hL : L.Fine (η ^ 2))
    (hM : ∀ i, (M i).Fine (η ^ 2))
    (href : ∀ i, (M i).Refines (len C) L (f i) (η ^ 8))
    (hy : P.Calm (fun j => (p j).point (y j)) A)
    (hr : ∀ i, P.Calm (fun j => (p j).point (r i j)) A)
    (hx : ∀ i, P.Calm (x i) A)
    (hsum : ∀ j, ∑ i, r i j = y j)
    (hadd : ∀ t : ℝ, 0 ≤ t →
      let u := fun j ↦ s j + t • y j
      ∀ i (a : κ i) (X' : C),
      dist (coneAdd (P.book X' (x i a))
        (P.book X' ((p (f i a)).point (u (f i a)))))
        (P.book X' ((p (f i a)).point (r i (f i a) + u (f i a))))
        ≤ δ * Real.sqrt (len C X'))
    (z : Score2 (Sb (P.J X))) :
    ∑ i, pairing (P.eval (M i) (x i)) z ≤
      pairing (P.eval L (fun j => (p j).point (y j))) z +
        evalConst * (Fintype.card ι + 1 : ℝ) * (δ + η * A) * dist z 0 := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun j ↦ P.amp ((p j).point (s j))).bddAbove
  let cost (β : ℝ) := δ + β * |c|
  have lim : Tendsto cost (𝓝[>] 0) (𝓝 δ) := by
    have h : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [cost] using (h.mul_const |c|).const_add δ
  refine ge_of_tendsto ((((lim.add_const _).const_mul _).mul_const _).const_add _) ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  have hδ' : δ ≤ cost β := le_add_of_nonneg_right (by positivity)
  refine PrefixAPI.support P p y r (fun j ↦ s j + β⁻¹ • y j)
    hη (hδ.trans hδ') hβ.le hL hM href hy hr hx hsum ?_ ?_ z
  · intro j
    rw [smul_add, smul_inv_smul₀ hβ.ne', ← sub_sub, sub_right_comm, sub_self, zero_sub,
      P.amp_point_neg, P.amp_point_smul, abs_of_pos hβ]
    refine le_add_of_nonneg_of_le hδ (mul_le_mul_of_nonneg_left ?_ hβ.le)
    exact (hc (Set.mem_range_self j)).trans (le_abs_self _)
  · intro i a X'
    exact (hadd β⁻¹ (by positivity) i a X').trans
      (mul_le_mul_of_nonneg_right hδ' (Real.sqrt_nonneg _))

namespace Stair

variable {Ω ι : Type} [Fintype ι] {p q A B : Reading Ω} {h : ℝ}

private theorem score_nonneg (d : Stair ι p q A B h) (dir : StairSide)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ι) :
    0 ≤ d.mask dir i + d.fee u v := by
  classical
  have ha : 0 ≤ d.a := fun _ ↦ ite_nonneg zero_le_one le_rfl
  have hp : 0 ≤ d.p := fun _ ↦ ite_nonneg zero_le_one le_rfl
  have hq : 0 ≤ d.q := fun _ ↦ ite_nonneg zero_le_one le_rfl
  refine add_nonneg ?_ (add_nonneg (smul_nonneg hu hp) (smul_nonneg hv hq))
  cases dir
  · exact add_nonneg ha (d.e_nonneg i)
  · exact ha.trans (le_sub_iff_add_le.mpr (d.add_e_le i))

end Stair

private theorem from_squared {ι : Type} [Fintype ι]
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {κ : Type} {k : ℕ} {d ℓ r : ℝ} (hℓ : 0 ≤ ℓ)
    (h : d ^ 2 ≤ ℓ * r * (2 * Nat.card κ * Nat.card ι * Real.log (Nat.card (Word K k)))) :
    d ≤ stairNoise K (Fintype.card ι) (r * Nat.card κ * k) * √ℓ := by
  refine (Real.le_sqrt_of_sq_le h).trans_eq ?_
  rw [stairNoise, ← Real.sqrt_mul' _ hℓ]
  rw [Nat.card_eq_fintype_card (α := ι), Nat.card_eq_fintype_card (α := Word K k),
    Word.card, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  congr 1
  ring

public theorem provePairStair [PrefixAPI] [BookAPI] : PairStair where
  full := by
    intro Ω K _ _ _ _ _ C D _ _ _ _ _ _ X ι κ _ _ _ n k η B σ _ α _
      P dir s r L M a hη hL hM hc hs f hf hr p q hp hq u v hu hv z
    let N := (Fintype.card ι : ℝ)
    have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos
    have huv : 0 ≤ 1+u+v := by positivity
    let A := N * ((1+u+v) * B)
    have hA : (1+u+v) * B ≤ A := le_mul_of_one_le_left (mul_nonneg huv hs.1) hN
    have hA' := (mul_nonneg huv hs.1).trans hA

    choose d lands using fun j ↦ (s j).stair.{0} (hf j) (hp j) (hq j) dir
    let R (i : ι) (j : α) := (d j).mask dir i + (d j).fee u v
    let y j := ∑ i, R i j
    have ey (j) : (dir.total (Fintype.card ι) (s j).base (s j).full).add
        ((stairFee u v (p j) (q j)).scale (Fintype.card ι)) = (d j).page.point (y j) :=
      ((d j).point_sum dir hu hv).symm

    have hy : P.Calm (fun j ↦ (d j).page.point (y j)) A := by
      refine ⟨hA', fun j ↦ ?_⟩
      beta_reduce
      rw [← ey]
      refine (dir.size_total_fee (hp j) (hq j) (s j).base_le_full hu hv hN P.rate_nonneg).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs.2 j) huv) (zero_le_one.trans hN)

    simp only [ey]
    rw [stairError, mul_left_comm (Fintype.card ι : ℝ) η]
    refine lean_support P (fun j ↦ (d j).page) y R (fun j ↦ (d j).slope)
      hη (Real.sqrt_nonneg _) hL hM hc hy ?_ ?_ (fun _ ↦ rfl) ?_ z
    · intro i
      refine ⟨hA', fun j ↦ le_trans ?_ (hy.2 j)⟩
      have h (b) : 0 ≤ R b j := (d j).score_nonneg dir hu hv b
      exact P.amp_point_mono _ (h i) (Finset.single_le_sum (fun b _ ↦ h b) (Finset.mem_univ i))
    · intro i
      refine ⟨hA', fun x ↦ le_trans ?_ hA⟩
      let j := a i x
      refine (size_add_fee (hp j) ((hq j).trans ((s j).base_le_along dir _)) hu hv
        P.rate_nonneg).trans ?_
      exact mul_le_mul_of_nonneg_left
        ((Reading.size_mono ((s j).along_le_full ..) P.rate_nonneg).trans (hs.2 j)) huv
    · intro t ht shift i x X'
      refine from_squared K ((len C).nonneg X') ?_
      rw [← P.book_rate]
      let j := a i x
      exact (d j).dist_fee dir hu hv (lands j i _ (hr i x))
        (hp j) ((hq j).trans ((s j).base_le_along dir _)) (P.book X')
        (((d j).pre_sum dir hu hv).smul ht)

end OAI.NumberTheory.Langlands
