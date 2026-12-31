module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Uniform mixing from the absence of ladders

A finite combinatorial variant of the double-limit argument at
`neutral:mixing`. Given a net of rows converging pointwise, we choose
many rows greedily. After n steps pick representative columns for all
discrepancy patterns on prefixes, ensuring all future rows are good on
these columns. Excessive discrepancies of the same sign in a column
would produce a ladder submatrix using the representatives.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Law

open Filter
open scoped Topology

variable {I K : Type*}

/-- A finite family of discrepancy relations. -/
structure Alerts (I : Type*) where
  X : Type
  bad : I → X → Prop
  good : I → X → Prop

namespace Alerts

variable (a : Alerts I) [Finite K]

def NoStair (R : Set I) (d : ℕ) : Prop :=
  ∀ (i : Fin d → I), (∀ j, i j ∈ R) →
  ∀ (x : Fin d → a.X), (∀ j k, j < k → a.bad (i j) (x k)) →
    ¬(∀ j k, k < j → a.good (i j) (x k))

def Pattern (i : ℕ → I) (n : ℕ) : Prop :=
  ∀ m < n, ∀ s ∈ (Finset.range m).powerset,
  (∃ x, ∀ j ∈ s, a.bad (i j) x) →
  ∃ y, (∀ j ∈ s, a.bad (i j) y) ∧ (∀ j < n, m < j → a.good (i j) y)

private theorem extend (i : ℕ → I) (n) (hi : a.Pattern i n)
    (U : Filter I) (hg : ∀ x, ∀ᶠ j in U, a.good j x) :
    ∀ᶠ j in U, a.Pattern (Function.update i n j) (n+1) := by
  unfold Pattern
  simp only [← Finset.mem_range]
  refine (eventually_all_finset _).mpr (fun m hm => (eventually_all_finset _).mpr (fun s hs => ?_))
  simp only [Finset.mem_range] at *
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm' | rfl
  · have he (v) (j) (hj : j ∈ s) : Function.update i n v j = i j :=
      Function.update_of_ne (lt_trans (Finset.mem_range.mp (Finset.mem_powerset.mp hs hj)) hm').ne _ _
    by_cases h : ∃ x, ∀ j ∈ s, a.bad (i j) x
    · obtain ⟨y,b,g⟩ := hi m hm' s hs h
      filter_upwards [hg y] with v hv
      exact fun _ => ⟨y, fun j hj => by rw [he v j hj]; exact b _ hj, fun j hj hmj => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
        · simpa [hj.ne] using g _ hj hmj
        · simpa⟩
    · filter_upwards with v
      rintro ⟨x,hx⟩
      exact (h ⟨x,fun j hj => by rw [← he v j hj]; exact hx _ hj⟩).elim
  · filter_upwards with v
    rintro ⟨x,hx⟩
    exact ⟨x,hx,by intros; omega⟩

theorem choosePattern (a : K → Alerts I) (U : Filter I) [U.NeBot]
    (hg : ∀ k x, ∀ᶠ j in U, (a k).good j x) (R : Set I) (hr : R ∈ U) (n : ℕ) :
    ∃ i : ℕ → I, (∀ j, i j ∈ R) ∧ ∀ k, (a k).Pattern i n := by
  induction n with
  | zero =>
    obtain ⟨v,hv⟩ := Filter.nonempty_of_mem hr
    exact ⟨fun _ => v, fun _ => hv, fun _ m hm => by omega⟩
  | succ n ih =>
    obtain ⟨i,hi,h⟩ := ih
    obtain ⟨v,hv,hv'⟩ := ((eventually_all.mpr fun k => extend (a k) i n (h k) U (hg k)).and
      (show ∀ᶠ j in U, j ∈ R from hr)).exists
    exact ⟨_, fun j => by by_cases hj : j = n <;> simp [hj,hi,hv'], hv⟩


variable {a} {R : Set I} {i : ℕ → I} {n d : ℕ}

open Classical in
theorem rare (p : a.Pattern i n) (h : a.NoStair R d) (hr : ∀ j, i j ∈ R) (x : a.X) :
    ((Finset.range n).filter fun j => a.bad (i j) x).card < d := by
  let s := (Finset.range n).filter fun j => a.bad (i j) x
  by_contra! hm
  let e := s.orderEmbOfFin rfl
  let f (j : Fin d) := e (Fin.castLE hm j)
  have mono : StrictMono f := fun _ _ h => e.strictMono h
  have mem (j) : f j ∈ s := s.orderEmbOfFin_mem rfl _
  have lt (j) : f j < n := Finset.mem_range.mp (Finset.mem_filter.mp (mem j)).1
  choose y b g using fun k => p (f k) (lt k) (Finset.range (f k) ∩ s)
    (Finset.mem_powerset.mpr Finset.inter_subset_left)
    ⟨x,fun _ hj => (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2⟩
  exact h (fun j => i (f j)) (fun _ => hr _) y
    (fun j k hj => b k _ (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (mono hj),mem j⟩))
    (fun j k hk => g k _ (lt j) (mono hk))

end Alerts


/-- Real-valued payoffs. -/
structure Signal (I : Type*) where
  X : Type
  row : I → X → ℝ
  goal : X → ℝ

namespace Signal

def alert (s : Signal I) (δ : ℝ) : Alerts I where
  X := s.X
  good i x := s.row i x - s.goal x ≤ δ
  bad i x := 2*δ < s.row i x - s.goal x

/-- For a positive tolerance, no-stair and boundedness on a tail. -/
def Regular (s : Signal I) (U : Filter I) : Prop :=
  (∀ x, Tendsto (fun i => s.row i x) U (𝓝 (s.goal x))) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in U, ∀ x, s.row i x - s.goal x ≤ M) ∧
  ∀ δ : ℝ, 0 < δ → ∃ (R : Set I) (_ : R ∈ U) (d : ℕ), (s.alert δ).NoStair R d

private theorem control {s : Signal I} {U : Filter I} (h : s.Regular U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ∈ U, ∀ᶠ n in atTop, ∀ i : ℕ → I, (∀ j, i j ∈ R) → (s.alert δ).Pattern i n →
      ∀ x, ∑ j ∈ Finset.range n, (s.row (i j) x - s.goal x) ≤ n*(3*δ) := by
  classical
  obtain ⟨M,hM,b⟩ := h.2.1
  obtain ⟨R,r,d,hd⟩ := h.2.2 _ hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (d*M/δ)
  refine ⟨R ∩ {i | ∀ x, s.row i x - s.goal x ≤ M}, inter_mem r b, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro i hi p x
  let bad j := (s.alert δ).bad (i j) x
  calc
    _ ≤ ∑ j ∈ Finset.range n, (2*δ + if bad j then M else 0) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      split
      · exact ((hi j).2 x).trans (le_add_of_nonneg_left (by positivity))
      · rename_i h
        rw [add_zero]
        exact le_of_not_gt h
    _ ≤ (n:ℝ)*(2*δ) + d*M := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Alerts.rare p hd (fun j => (hi j).1) x).le) hM)
    _ ≤ _ := by
      have g : d*M ≤ n*δ := (div_le_iff₀ hδ).mp (hN.le.trans (by exact_mod_cast hn))
      linarith

theorem empirical [Finite K] (s : K → Signal I) (U : Filter I) [U.NeBot]
    (h : ∀ k, (s k).Regular U) (R : Set I) (r : R ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i : Fin n → I, (∀ j, i j ∈ R) ∧
      ∀ k x, (∑ j, (s k).row (i j) x) / n - (s k).goal x ≤ ε := by
  let δ := ε/3
  have hδ : 0 < δ := by positivity
  choose A a b using fun k => control (h k) hδ
  filter_upwards [eventually_all.mpr b, eventually_gt_atTop 0] with n hn hp
  have good (k) (x) : ∀ᶠ j in U, ((s k).alert δ).good j x := by
    filter_upwards [((h k).1 x).eventually (gt_mem_nhds
      (show (s k).goal x < δ + (s k).goal x from lt_add_of_pos_left _ hδ))] with j hj
    exact sub_le_iff_le_add.mpr (le_of_lt hj)
  obtain ⟨i,hi,p⟩ := Alerts.choosePattern (fun k => (s k).alert δ) U good
    (R ∩ ⋂ k, A k) (inter_mem r (iInter_mem.mpr a)) n
  refine ⟨fun j => i j, fun j => (hi j).1, fun k x => ?_⟩
  have g := hn k i (fun j => Set.mem_iInter.mp (hi j).2 k) (p k) x
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Fin.sum_univ_eq_sum_range] at g
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  dsimp [δ] at *
  linarith

end Signal
end OAI.NumberTheory.Langlands.Law

