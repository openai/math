module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Thorn
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.AntiphonAPI

/-!
# Negative tests from single responses

Margins in these lemmas may be signed.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Filter Topology EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K} {I : Type*}

namespace NegativeTest

theorem pi {J : Type*} [Fintype J] {C : J → Lab K} {o : ∀ j, State G (C j)}
    {y : ∀ j, I → ℝ → State G (C j)} {E k γ : J → ℝ} {i : I} {r : ℝ}
    (h : ∀ j, NegativeTest r (E j) (k j) (γ j) (o j) (y j) i) (p : Parts A C) :
    NegativeTest r (∑ j, E j) (∑ j, k j) (∑ j, γ j)
      (tensPi p o) (fun i t ↦ tensPi p fun j ↦ y j i t) i := by
  choose z b hb he ht hc using h
  refine ⟨Thorn.pi p z, ∑ j, b j, ?_, ?_, ?_, ?_⟩
  · simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hb j)
  · rw [Thorn.energy_pi, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ ↦ he j)
  · filter_upwards [eventually_all.mpr ht] with t ha
    rw [Thorn.pulse_pi, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ ↦ ha j)
  · intro i' hi
    filter_upwards [eventually_all.mpr fun j ↦ hc j i' hi] with t ha
    rw [Thorn.pulse_pi, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ ↦ ha j)

variable {r E k γ : ℝ} {o : State G A} {y : I → ℝ → State G A} {i : I}

theorem mono (h : NegativeTest r E k γ o y i) {k' γ' : ℝ} (hk : k ≤ k') (hg : γ' ≤ γ) :
    NegativeTest r E k' γ' o y i := by
  obtain ⟨z, b, hb, he, ht, hc⟩ := h
  refine ⟨z, b, by linarith, by linarith, ht, fun j hj ↦ ?_⟩
  filter_upwards [hc j hj, self_mem_nhdsWithin] with t h (ht : 0 < t)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) ht.le) h

theorem up {L : LabelKit} {H : Geo L} {F : KitFun K L}
    {o : State (H.pull F) A} {y : I → ℝ → State (H.pull F) A}
    (h : NegativeTest r E k γ o y i) :
    NegativeTest r E k γ (repeated o) (fun i t ↦ repeated (y i t)) i := by
  obtain ⟨z, b, hb, he, ht, hc⟩ := h
  refine ⟨z.up, b, hb, ?_, ?_, ?_⟩
  · rwa [Thorn.energy_up]
  · simp only [Thorn.pulse_up]; exact ht
  · simp only [Thorn.pulse_up]; exact hc

end NegativeTest

open Traj Compression ArithmeticIntersections.Meters

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {M : Lab finiteKit}

theorem Replies.test {P : PhysicalModel p H} {w : ℝ} {z : Msg ι Unit M} {u : I → Entry p ι}
    {i : I} {K A σ γ ε C a r δ : ℝ} {f b}
    (h : Replies P w z K A σ γ ε C (u i) a f b)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (ha : 0 < a) (hu : ∀ j, (u j).Ready K A)
    (hs : δ ≤ -ε ∨ (δ ≤ γ ∧ ∀ j, j ≠ i → (u i).Sep (u j) K A σ)) :
    let W := r * a ^ 2 * w
    NegativeTest r (W * z.disp H w) (W * C) (W * δ) 0
      (fun j t ↦ (u j).play P z (t * a)) i := by
  intro W
  have ht : Tendsto (fun t ↦ t * a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (x := 𝓝 (0 : ℝ)) |>.mul_const a)), by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos ht ha⟩
  have hwn : 0 ≤ W := by unfold W; positivity
  refine ⟨f, W * b, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp h.bias).2 hwn]
  · unfold W
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h.energy hr
         _ = _ := by ring
  · filter_upwards [ht.eventually h.target] with t he
    refine (mul_le_mul_of_nonneg_left he hr).trans ?_
    unfold W
    exact le_of_eq (by ring)
  · intro j hj
    filter_upwards [ht.eventually (Ioc_mem_nhdsGT (hu j).pos)] with t ht'
    have htaw : 0 ≤ t * a * a * w := mul_nonneg (mul_nonneg ht'.1.le ha.le) hw
    unfold W
    calc
      _ = r * (t * a * a * w * (b + δ)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hr
        rcases hs with h'|⟨h', hg⟩
        · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) htaw) (h.lower _ (hu j) _ ht')
        · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) htaw)
            (h.gap _ (hu j) (hg j hj) _ ht')

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
