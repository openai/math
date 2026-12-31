module
public import OAI.NumberTheory.Langlands.WireSys.Cartridge
import OAI.NumberTheory.Langlands.WireSys.Estimates
public import OAI.Combinatorics.Langlands.GapInf

/-!
# Packing lower bound for a pair of recoveries

An overfilled grid of low-time centers produces a cut on a tape. Its
recovery fiber (via high focus translates) cannot lose much rank if
sufficiently late. Use opposite thresholds together, so the total
available rank is fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open Combinatorics.Langlands

open Filter
open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {A B W : C}

/-- Storage cut (grid packing). -/
def bin {J : Type} [Fintype J] (p : J → S.pred A) (x : J → S.pred B) : S.pred (A ⊗ₒ B) :=
  Finset.univ.inf fun j => S.pylon (p j) (x j)

/-- Each fiber from storage contributes at least its part of the rank
on average, when denominators have trivial common intersection. -/
theorem slice_storage {n : ℕ} (p : Fin n → S.pred A)
    (hp : Finset.univ.inf p = ⊥) (K : S.pred (A ⊗ₒ B)) :
    rk K ≤ ∑ i, gap K (S.ten.cyl B (p i)) := by
  have e (s : Finset (Fin n)) : S.ten.cyl B (s.inf p) = s.inf fun i => S.ten.cyl B (p i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => simp [ih]
  have h := gap_finset_inf_right Finset.univ (fun i => S.ten.cyl B (p i)) K
  rw [← e, hp] at h
  simpa [gap] using h

variable [S.Independent]

theorem bin_total {J : Type} [Fintype J] (p : J → S.pred A) (x y : J → S.pred B)
    (hp : S.mass B = 1) (hr : ∀ i, rk (x i) + rk (y i) = 1) :
    2 * S.mass A - (∑ i, (S.mass A - rk (p i))) ≤ rk (S.bin p x) + rk (S.bin p y) := by
  have h (z : J → S.pred B) : S.mass A - rk (S.bin p z) ≤
      ∑ i, (S.mass A - rk (S.pylon (p i) (z i))) := by
    simpa only [bin, gap, top_inf_eq, rk_top, mass_tensor, hp, mul_one] using
      gap_finset_inf_right Finset.univ (fun i => S.pylon (p i) (z i)) ⊤
  have h' := add_le_add (h x) (h y)
  rw [← Finset.sum_add_distrib] at h'
  have e (i : J) :
      S.mass A - rk (S.pylon (p i) (x i)) + (S.mass A - rk (S.pylon (p i) (y i))) =
        S.mass A - rk (p i) := by
    rw [rk_pylon, rk_pylon, hp, eq_sub_iff_add_eq.mpr (hr i)]
    ring
  simp only [e] at h'
  linarith

/-- Every cofinal subset admits a finite family of denominators with
trivial intersection. -/
def Slices {I : Type} (F : Filter I) (m e : ℝ) (p : I → S.pred A) : Prop :=
  ∀ P : I → Prop, (∃ᶠ i in F, P i) →
    ∃ (n : ℕ) (ι : Fin n → I), (∀ i, P (ι i)) ∧
      n * m ≤ (1 + e) * S.mass A ∧ Finset.univ.inf (p ∘ ι) = ⊥

variable {S} {I : Type} {F : Filter I} {m e : ℝ} {p : I → S.pred A}

omit [S.Independent] in
theorem Slices.eventually (hs : S.Slices F m e p)
    (hA : 0 < S.mass A) (he : 0 < e) (heu : e ≤ 1/10) (K L : S.pred (A ⊗ₒ B))
    (hk : (1 - 4 * e) * S.mass A ≤ rk K + rk L) :
    ∀ᶠ i in F, (1 - 6 * e) * m ≤ gap K (S.ten.cyl B (p i)) + gap L (S.ten.cyl B (p i)) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨n, ι, h, hw, h0⟩ := hs _ h
  apply lt_irrefl ((1 - 4 * e) * S.mass A)
  refine lt_of_le_of_lt (hk.trans (add_le_add
    (S.slice_storage (p ∘ ι) h0 K) (S.slice_storage (p ∘ ι) h0 L))) ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin n, (1 - 6 * e) * m := Finset.sum_le_sum fun i _ => (not_le.mp (h i)).le
    _ = (1 - 6 * e) * (n * m) := by simp; ring
    _ ≤ (1 - 6 * e) * ((1 + e) * S.mass A) :=
      mul_le_mul_of_nonneg_left hw (by linarith)
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by nlinarith) hA

theorem Slices.rdist_pick {J : Type} [Fintype J] (hs : S.Slices F (S.mass W) e p)
    (hA : 0 < S.mass A) (he : 0 < e) (heu : e ≤ 1/10)
    (hB : S.mass B = 1)
    (l : J → S.pred A) (x y : J → S.pred B)
    (hl : ∑ j, (S.mass A - rk (l j)) ≤ (1 + 4 * e) * S.mass A)
    (hr : ∀ j, rk (x j) + rk (y j) = 1)
    (q : Mor W A) (hq : ∀ i, S.Needle q (p i)) :
    ∀ᶠ i in F, ∀ u v : S.pred B, rk u + rk v = 1 →
      rdist (S.pick q (p i) (S.bin l x)) (S.ten.lcyl W u) ≤
        2 * (gap (S.bin l x) (S.pylon (p i) u) + gap (S.bin l y) (S.pylon (p i) v)) +
          6 * e * S.mass W := by
  have h := S.bin_total l x y hB hr
  filter_upwards [hs.eventually hA he heu (S.bin l x) (S.bin l y) (by linarith)] with i hi
  intro u v huv
  rw [← (hq i).rk_pick, ← (hq i).rk_pick] at hi
  rw [← (hq i).gap_pick, ← (hq i).gap_pick]
  let z := S.pick q (p i) (S.bin l y)
  suffices rdist (S.pick q (p i) (S.bin l x)) (S.ten.lcyl W u) +
      rdist z (S.ten.lcyl W v) ≤
        2 * (gap (S.pick q (p i) (S.bin l x)) (S.ten.lcyl W u) +
          gap z (S.ten.lcyl W v)) + 6 * e * S.mass W from
    le_trans (le_add_of_nonneg_right (rdist_nonneg ..)) this
  have e' (x y : S.pred (W ⊗ₒ B)) : rdist x y = 2 * gap x y + rk y - rk x := by
    rw [rdist, gap, gap, inf_comm y]
    ring
  rw [e', e', rk_lcyl, rk_lcyl]
  linarith [congrArg (S.mass W * ·) huv]

end OAI.NumberTheory.Langlands.WireSys
