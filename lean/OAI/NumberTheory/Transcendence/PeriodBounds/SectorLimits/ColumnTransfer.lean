module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ExpectedCost

/-!
## Single-column score transfer

The scoreless form (`Sheet.Bridge.deficit`) is a direct application
of the bridge upper bounding prices on all columns but one.

For scores (`Sheet.Bridge.lend`) we still use *unscored* means, sector by
sector. This is a variant of `OAI.NumberTheory.Transcendence.PeriodRelations.Score.bath_bridge`, adapting its proof,
with two differences: any rational place as target, and the precise loss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Arith EmbeddingLaw MeasureTheory
attribute [local instance] Arith.primes_fact
open scoped Classical

variable {K X : Type} [Field K] {t g : ℝ} {d n : ℕ} {L N : Layout Plane X}

private def Band.spun (b : Band L d) (n : ℕ) : Band (L.pow n) (d ^ n) where
  I := b.I
  src := b.src
  A := fun i => Fin n → b.A i
  card := by simp [Finset.prod_pow,b.card]
  msg := fun i w a => b.msg i (w a)
  reads := fun i _ _ h => funext fun a => b.reads i _ _ (h a)

lemma Spread.spun (h : Spread L N g d) (n : ℕ) :
    Spread (L.pow n) (N.pow n) g (d ^ n) := by
  obtain ⟨u, l, r, hu, h⟩ := h
  refine ⟨u, l.spun n, r.spun n, hu, fun s _ _ e hl hr a =>
    h s _ _ (e a) (fun i t => congrFun (hl i t) a) (fun i t => congrFun (hr i t) a)⟩

variable [Fintype X]

lemma size_piece (v : RPlace) (q : Sector L n) (y : X → completedAt v) :
    size v (piece q y) ≤ size v (tpow y n) := by
  have h (z) : ‖piece q y z‖ ≤ ‖tpow y n z‖ := by
    rw [piece,Pi.mul_apply,mask]
    split
    · rw [mul_one]
    · rw [mul_zero,norm_zero]; exact norm_nonneg _
  by_cases hv : v = none
  · subst v; exact eu_mono h
  · rw [size_norm hv,size_norm hv]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun z =>
      (h z).trans (norm_le_pi_norm _ _)

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {x : X → K}

lemma tailFee_piece (v : RPlace) (hx : x ≠ 0) {q : Sector L n} (hq : piece q x ≠ 0) :
    tailFee v (piece q x) ≤ n * tailFee v x := by
  have h : tailFee v (tpow x n) = n * tailFee v x := by
    rw [tpow,tailFee_tpi v (fun _ => hx)]
    simp
  rw [← h]
  unfold tailFee
  refine integral_mono
    (integrable_event _ (fun y => Real.log (size v y)) measurable_id)
    (integrable_event _ (fun y => Real.log (size v y)) measurable_id)
    (fun σ => Real.log_le_log (size_pos v (fun e => hq ?_)) ?_)
  · funext z; apply σ.injective; simpa using congrFun e z
  · rw [piece_map, show σ ∘ tpow x n = tpow (σ ∘ x) n from funext fun _ => map_prod ..]
    exact size_piece v q _

lemma summable_tailFee_else (x : X → K) (v : RPlace) :
    Summable (fun w => if w = v then 0 else tailFee w x) := by
  simpa using summable_tailFee_off x {v}

variable [Nonempty X] {S : Set RPlace} {B : ConicProfile K} {D : Sheet B S t}

lemma Sheet.Bridge.deficit (h : D.Bridge)
    (hx : x ≠ 0) (hg : 0 < g) (hd : 0 < d) (hs : Spread L N g d)
    (v : RPlace) (hv : v ∈ S) :
    B.log L x + t/2 * Real.log d -
        ({dyadic, none, v} : Finset _).card * B.margin L N x g d -
        Real.log 2 / (2*g) * t^2 * Real.log d ≤
      D.mean v hv L x + t * ∑' w, if w = v then 0 else tailFee w x := by
  have h' := h L N x hx g d hg hd hs {none, v}
    (by simp [Set.insert_subset_iff,hv,D.arch]) (by simp)
    _ (summable_tailFee_off x _) (fun _ => le_rfl)
  rw [Finset.attach_insert, show ({v} : Finset _).attach = {⟨v, by simp⟩} by rfl,
    Finset.image_singleton] at h'
  by_cases e : none = v
  · subst v
    simp at h' ⊢
    linarith only [h']
  rw [(summable_tailFee_else x v).tsum_eq_add_tsum_ite none, ite_eq_right e]
  rw [Finset.sum_insert (by simp [e]), Finset.sum_singleton] at h'
  simp only [← ite_or, Finset.mem_insert, Finset.mem_singleton] at h' ⊢
  linarith only [h',D.mean_upper none D.arch L x]

lemma Sheet.Bridge.lend (h : D.Bridge) (ht : 0 < t)
    (hx : x ≠ 0) {s} (hc : IsScore L s) (hg : 0 < g) (hd : 0 < d)
    (hs : Spread L N g d)
    (v : RPlace) (hv : v ∈ S) {a : ℝ}
    (ha : ∀ n : ℕ, 0 < n → ∀ q : Sector L n, piece q x ≠ 0 →
      D.mean v hv (L.pow n) (piece q x) + total s n (sample q) ≤ n * a) :
    fee B.z L (B.incl ∘ x) s + t/2 * Real.log d -
        ({dyadic, none, v} : Finset _).card *
          (fee B.z L (B.incl ∘ x) s + 2*g*Real.log d - fee B.z N (B.incl ∘ x) s) -
        Real.log 2 / (2*g) * t^2 * Real.log d ≤
      a + t * ∑' w, if w = v then 0 else tailFee w x := by
  let k : ℝ := ({dyadic, none, v} : Finset _).card
  have hk : 1 ≤ k := by unfold k; exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty ..)
  have kp : 0 < k := by positivity
  let cap :=
    a + t * (∑' w, if w = v then 0 else tailFee w x) +
      Real.log 2 / (2*g) * t^2 * Real.log d +
      k * (fee B.z L (B.incl ∘ x) s + 2*g*Real.log d) -
      fee B.z L (B.incl ∘ x) s - t/2 * Real.log d
  suffices z : fee B.z N (B.incl ∘ x) s ≤ cap / k by
    have e := (le_div_iff₀ kp).mp z
    unfold cap k at e; linear_combination e
  have hne : B.incl ∘ x ≠ 0 :=
    fun e => hx (funext fun z => B.incl.injective (by simpa using congrFun e z))
  apply fee_le_of_sector hc hne
  intro n hn q hq
  have low := (fee_le_iff_sector (v := B.z) hc hne).mp le_rfl n hn q hq
  rw [← piece_map] at low hq ⊢
  have pne : piece q x ≠ 0 := fun e => hq (by rw [e]; ext; simp)
  have hf :
      (∑' w, if w = v then 0 else tailFee w (piece q x)) ≤
        n * ∑' w, if w = v then 0 else tailFee w x := by
    rw [← tsum_mul_left]
    refine (summable_tailFee_else _ _).tsum_le_tsum (fun w => ?_) ((summable_tailFee_else _ _).mul_left _)
    split
    · rw [mul_zero]
    · exact tailFee_piece _ hx pne
  have mid := h.deficit pne hg (pow_pos hd n) (hs.spun n) v hv
  specialize ha n hn q pne
  rw [← mul_div_assoc, le_div_iff₀ kp]
  simp only [Nat.cast_pow,ConicProfile.margin,ConicProfile.log,ice,Real.log_pow] at mid
  unfold cap ice
  have hk' : 0 ≤ k - 1 := by linarith only [hk]
  unfold k at *
  linear_combination mid + (({dyadic, none, v} : Finset _).card - (1:ℝ)) * low + ha + t * hf

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
