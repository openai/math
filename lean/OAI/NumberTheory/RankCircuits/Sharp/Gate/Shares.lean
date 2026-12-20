module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Patch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real

namespace Token

/-- A rounded allocation in which each child gets at most
0.99 times the tokens. -/
structure Allocation (k : ℕ) (s : Share) where
  n : Trio ℕ
  total : n.total = k
  shrinks j : n j ≤ 0.99 * (k : ℝ)
  close j : |(n j : ℝ) - s.val j * k| ≤ 4
  le j : n j ≤ 50 * s.val j * (k : ℝ)

/-!
Strategy: two shares are at least 1/50. Give those two
one token each. Remaining tokens: distribute according to
floor of fractions, surplus to one of those two.
-/

private lemma two_large (s : Share) :
    ∃ i j, i ≠ j ∧ 1/50 ≤ s.val i ∧ 1/50 ≤ s.val j := by
  have e := s.property.total
  unfold Trio.total at e
  by_cases h : s.val 0 < 1/50
  · exact ⟨1,2,by decide,by cash [s.property.upper 2],by cash [s.property.upper 1]⟩
  by_cases g : s.val 1 < 1/50
  · exact ⟨0,2,by decide,by cash,by cash [s.property.upper 0]⟩
  exact ⟨0,1,by decide,by cash,by cash⟩

private lemma side {n : Trio ℕ} (i : Fin 3) : n i ≤ n.total := by
  refine three (P := fun j => n j ≤ n.total) ?_ ?_ ?_ i <;> cash unfold [Trio.total]

private lemma sum_total (n : Trio ℕ) : ∑ i, n i = n.total := by
  rw [Fin.sum_univ_three, add_assoc]; rfl

private lemma sides {n : Trio ℕ} {i j} (h : i ≠ j) :
    n i + n j ≤ n.total := by
  rw [← sum_total, ← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma allocate {k : ℕ} (hk : 2 ≤ k) (s : Share) : Nonempty (Allocation k s) := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_large s
  let f : Trio ℕ := fun l => ⌊s.val l * (k - 2 : ℝ)⌋₊
  have hf l : (f l : ℝ) ≤ s.val l * (k - 2 : ℝ) ∧
      s.val l * (k - 2 : ℝ) < f l + 1 := by
    constructor <;> cash [s.property.nonneg l] unfold [f]
  let r := k - 1 - f.total
  have hr : 1 ≤ r ∧ r ≤ 3 ∧ f.total + r + 1 = k := by
    have e : f.total + 2 ≤ k ∧ k < f.total + 5 := by
      constructor <;> cash only [hf 0,hf 1,hf 2,s.property.total] unfold [Trio.total] over ℝ
    unfold r; omega
  let n : Trio ℕ := fun l =>
    f l + (if l = i then r else 0) + (if l = j then 1 else 0)
  have e : n.total = k := by
    rw [← sum_total]
    simpa [n,Finset.sum_add_distrib,sum_total] using hr.2.2
  have n0 (l) : n l ≤ k := e ▸ side l
  refine ⟨n,e,?_,?_,?_⟩
  · have ni : k * (0.01 : ℝ) ≤ n i := by
      simp [n,hij]; cash [hf i]
    have nj : k * (0.01 : ℝ) ≤ n j := by
      simp [n,Ne.symm hij]; cash [hf j]
    intro l
    by_cases h : l = i
    · rw [h]
      cash [sides (n := n) hij]
    cash [sides (n := n) h]
  · intro l
    have h : f l ≤ n l ∧ n l ≤ f l + 4 := by
      unfold n; split_ifs <;> omega
    cash [hf l, s.property.nonneg l,s.property.upper l]
  · intro l
    by_cases a : l = i
    · rw [a]; cash [n0 i]
    by_cases b : l = j
    · rw [b]; cash [n0 j]
    simp [n,a,b]
    cash [hf l, s.property.nonneg l]

/-- Precision for one node's patching step. -/
def precision (t : ℝ) (k : ℕ) := 100 * (t + log k)

/-- Log-frequency window radius. -/
def radius (t : ℝ) (k : ℕ) := exp (-5*t) / k

/-- Allowed log mass centers relative to unit frequency. -/
def Center (k : ℕ) (a : ℝ) := |a - log k| ≤ 2 + 10^5/k

lemma Center.root {k L : ℕ} (hk : 1 ≤ k) (hle : k ≤ L) (h : L ≤ 2*k) :
    Center k (log L) := by
  have : |log L - log k| ≤ 2 := by rw [abs_le]; constructor <;> lcash
  cash unfold [Center]

lemma radius_pos (t) {k} (hk : 0 < k) : 0 < radius t k := by
  lcash unfold [radius]

lemma precision_big {t} (ht : 32 ≤ t) {k} (hk : 0 < k) : 32 ≤ precision t k := by
  lcash unfold [precision]

private lemma log_bound {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a : x - y ≤ d*y) (b : y - x ≤ d*x) :
    |log x - log y| ≤ d := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  have g := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h
  rw [log_div hy.ne' hx.ne'] at g
  cash

namespace Allocation

variable {k : ℕ} {s : Share} {j : Fin 3} (m : Allocation k s) {t : ℝ}

lemma lt (hk : 0 < k) (j) : m.n j < k := by cash [m.shrinks j] over ℝ

lemma positive (hj : 0 < m.n j) : 0 < k := by cash [m.shrinks j] over ℝ

lemma share_pos (hj : 0 < m.n j) : 0 < s.val j := by cash [m.le j]

lemma zero (ht : 32 ≤ t) (h : s.val j ≤ exp (-precision t k)) :
    m.n j = 0 := by
  by_contra! ne
  have : 0 < m.n j := by omega
  lcash [m.positive this,m.le j] unfold [precision] over ℝ

lemma center (hj : 0 < m.n j) {a} (ha : Center k a) :
    Center (m.n j) (a + log (s.val j)) := by
  have hk := m.positive hj
  have hs := m.share_pos hj
  have h : |log (s.val j * k) - log (m.n j)| ≤ 200 / (m.n j) :=
    log_bound (by cash) (by cash) (by cash [m.close j])
      (by cash [m.close j,m.le j])
  rw [log_mul hs.ne' (by cash)] at h
  cash [m.shrinks j] unfold [Center]

lemma window (ht : 32 ≤ t) (hj : 0 < m.n j) {a z r q : ℝ}
    (hr : 0 < r) (h : |log r - (z + a)| ≤ 1.001 * radius t k)
    (hq : 0 < q) (g : |q/r - s.val j| ≤ exp (-precision t k)) :
    |log q - (z + (a + log (s.val j)))| ≤ radius t (m.n j) := by
  have hk := m.positive hj
  have hs := m.share_pos hj
  have e : exp (-precision t k) ≤ (radius t k / 1000) * (s.val j / 2) := by
    lcash only [ht,hj,hk,m.le j] unfold [precision,radius]
  have r0 := radius_pos t hk
  have r1 : radius t k ≤ 1 := by lcash only [ht,hk] unfold [radius]
  have hq' : s.val j / 2 ≤ q/r := by cash
  have b : |log (q/r) - log (s.val j)| ≤ radius t k / 1000 :=
    log_bound (div_pos hq hr) hs (by cash) (by cash)
  rw [log_div hq.ne' hr.ne'] at b
  have e' : 1.002 * radius t k ≤ radius t (m.n j) := by
    cash only [hk,hj,m.shrinks j,exp_pos (-5*t)] unfold [radius]
  cash only [h,b,e']

end Allocation
end Token

end OAI.NumberTheory.RankCircuits.Sharp
