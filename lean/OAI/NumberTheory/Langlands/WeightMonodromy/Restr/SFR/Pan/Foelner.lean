module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pan
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Følner sets for our additive groups

Use the polynomial growth of the sets of sums of given elements
with bounded multiplicity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open Filter
open scoped Topology
open Classical

namespace Pan

variable {M : Type} [AddCommGroup M] (t : Finset M)

private def ball (n : ℕ) : Pan M where
  s := Finset.univ.image fun m : t → Fin (n+1) => ∑ i, (m i : ℕ) • (i : M)
  ne := Finset.univ_nonempty.image _

private theorem card_ball (n : ℕ) :
    (ball t n).s.card ≤ (n+1) ^ t.card := by
  unfold ball
  exact Finset.card_image_le.trans_eq (by simp)

private theorem mem_ball {n : ℕ} {x : M} :
    x ∈ (ball t n).s ↔ ∃ m : t → ℕ, (∀ i, m i ≤ n) ∧ ∑ i, m i • (i : M) = x := by
  simp only [ball, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, e⟩
    exact ⟨_, fun i => Nat.lt_succ_iff.mp (m i).isLt, e⟩
  · rintro ⟨m, hm, e⟩
    exact ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩, e⟩

private theorem ball_mono (n : ℕ) : (ball t n).s ⊆ (ball t (n+1)).s := by
  intro x hx
  obtain ⟨m, h, e⟩ := (mem_ball t).mp hx
  exact (mem_ball t).mpr ⟨m, fun i => (h i).trans n.le_succ, e⟩

private theorem add_mem_ball (a : t) {n : ℕ} {x : M} (hx : x ∈ (ball t n).s) :
    x + a ∈ (ball t (n+1)).s := by
  obtain ⟨m, h, rfl⟩ := (mem_ball t).mp hx
  rw [mem_ball]
  refine ⟨fun i => m i + if i = a then 1 else 0, fun i => add_le_add (h i) ?_, ?_⟩
  · split <;> simp
  · simp [add_smul, Finset.sum_add_distrib, ite_smul]

private theorem edge_ball (a : M) (ha : a ∈ t) (n : ℕ) :
    ((ball t n).edge (· + a)).card + (ball t n).s.card ≤ (ball t (n+1)).s.card := by
  apply le_trans _ (Finset.card_sdiff_add_card_eq_card (ball_mono t n)).le
  refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (fun i => i.val + a) ?_ ?_) _
  · intro i hi
    exact Finset.mem_sdiff.mpr
      ⟨add_mem_ball t ⟨a, ha⟩ i.property, (mem_edge _ _ _).mp hi⟩
  · exact fun i _ j _ h => Subtype.ext (add_right_cancel h)

private theorem slow {r : ℝ} (hr : 1 < r) :
    ∃ n, ((ball t (n+1)).s.card : ℝ) < (ball t n).s.card * r := by
  by_contra! h
  have hr0 := zero_lt_one.trans hr
  have lb (n : ℕ) : r^n ≤ (ball t n).s.card := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (ball t 0).ne.card_pos
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hr0.le).trans (h n)
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt t.card hr).eventually
    (gt_mem_nhds (inv_pos.mpr hr0))
  obtain ⟨n, hn, e⟩ := ((eventually_gt_atTop 0).and ev).exists
  obtain _|n := n
  · exact (lt_irrefl _ hn).elim
  have bad : (↑(n+1 : ℕ) : ℝ)^t.card < r^n := by
    simpa only [pow_succ' r, inv_mul_cancel_left₀ hr0.ne'] using
      (div_lt_iff₀ (pow_pos hr0 (n+1))).mp e
  exact bad.not_ge ((lb n).trans (by exact_mod_cast card_ball t n))

private theorem exists_small {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Pan M, ∀ a ∈ t, F.loss (· + a) < ε := by
  obtain ⟨n, hn⟩ := slow t (show 1 < ε + 1 by simpa)
  refine ⟨ball t n, fun a ha => ?_⟩
  rw [loss, k, inv_mul_lt_iff₀ (by exact_mod_cast (ball t n).ne.card_pos)]
  rw [mul_add, mul_one] at hn
  exact lt_of_add_lt_add_right (lt_of_le_of_lt (by exact_mod_cast edge_ball t a ha n) hn)

public theorem exists_foelner (M : Type) [AddCommGroup M] :
    ∃ U : UFrame (Pan M), Foelner U := by
  let I := Finset M × (Set.Ioi (0 : ℝ))ᵒᵈ
  choose F hF using fun i : I => exists_small i.1 (OrderDual.ofDual i.2).property
  refine ⟨⟨(Ultrafilter.of atTop).map F⟩, fun a => tendsto_order.2 ⟨?_, ?_⟩⟩
  · exact fun b hb => Eventually.of_forall fun _ => hb.trans_le (loss_nonneg _ _)
  · intro ε hε
    change ∀ᶠ i in (Ultrafilter.of (atTop : Filter I)).toFilter, (F i).loss (· + a) < ε
    apply (Ultrafilter.of_le atTop)
    exact eventually_atTop.mpr
      ⟨({a}, OrderDual.toDual (⟨ε, hε⟩ : Set.Ioi (0 : ℝ))),
        fun i hi => (hF i a (hi.1 (Finset.mem_singleton_self _))).trans_le hi.2⟩

end Pan
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
