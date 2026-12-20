/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Range
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.Cash.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Polygon


open NSA

variable {g : Scale} {n : ℕˢ}

/-- Capped residue of step number, convenient for legality. -/
def idx (g : Scale) (n i : ℕˢ) := g.res (min (i : ℝˢ) n)

theorem idx_legal (hn : g.Mod n) : Legal (idx g n) := by
  refine g.legal_res_of_mod (by legal) fun i => ?_
  have : 0 ≤ min (i : ℝˢ) n := by cash
  trop

theorem idx_eq {i : ℕˢ} (hi : i ≤ n) : idx g n i = g.res i := by
  rw [idx, min_eq_left (by cash)]

theorem idx_zero : idx g n 0 = 0 := by
  rw [idx_eq (by cash), show ((0 : ℕˢ) : ℝˢ) = 0 by cash, Scale.res_zero]

theorem idx_self : idx g n n = g.res n := idx_eq le_rfl

theorem idx_box (hn : g.Mod n) (i : ℕˢ) :
    0 ≤ idx g n i ∧ idx g n i ≤ g.res n := by
  have : 0 ≤ min (i : ℝˢ) n := by cash
  unfold idx
  constructor <;> rtrop

theorem res_big (hn : g.Mod n) (pos : 0 < n) : 1 ≤ g.res n := by
  have : (1 : ℝˢ) ≤ n := by cash
  rtrop


theorem idx_succ (hn : g.Mod n) {i : ℕˢ} (hi : i < n) :
    idx g n (i+1) = idx g n i + 1 := by
  rw [idx_eq (by standardize with hi; omega), idx_eq hi.le,
    show ((i+1 : ℕˢ) : ℝˢ) = i+1 by cash]
  have : (0 : ℝˢ) ≤ i ∧ (i : ℝˢ) ≤ n := ⟨by cash, by cash⟩
  rtrop

variable {f : ℕˢ → g.R}

theorem max_exists (hf : Legal f) (hn : g.Mod n) :
    ∃ i ≤ n, ∀ j ≤ n, f j ≤ f i :=
  hf.maxNat (by trop [g.below])

theorem strict (hf : Legal f) (hn : g.Mod n)
    (hs : ∀ i < n, f i < f (i+1)) : f 0 ≤ f n := by
  obtain ⟨i, hi, h⟩ := max_exists hf hn
  rcases hi.eq_or_lt with rfl | lt
  · exact h 0 (by cash)
  · exact ((hs i lt).not_ge (h _ (by standardize with lt; omega))).elim

/-- Telescope bounded changes along hyperfinite interval. -/
theorem step (hf : Legal f) (hn : g.Mod n) (c : g.R)
    (hs : ∀ i < n, f (i+1) ≤ f i + c) :
    f n ≤ f 0 + g.res n * c := by
  by_contra! h
  by_cases h0 : n = 0
  · subst n
    cash [idx_zero (g:=g) (n:=0), idx_self (g:=g) (n:=0)]

  have := res_big hn (by standardize with h0; omega)
  obtain ⟨d, cd, hd⟩ : ∃ d > c, f 0 + g.res n * d < f n := by
    refine ⟨c + (f n - (f 0 + g.res n * c)) / (2*g.res n), ?_, ?_⟩ <;> cash
  have := idx_legal hn
  have z : idx g n 0 * d - f 0 ≤ idx g n n * d - f n := by
    apply strict (f := fun i => idx g n i * d - f i) (by legal) hn
    intro i hi
    rw [idx_succ hn hi]
    cash only [hs i hi, cd]
  rw [idx_self,idx_zero] at z
  cash only [hd,z]

/-- Discrete maximum principle. -/
theorem barrier (hf : Legal f) (hn : g.Mod n) (ε : g.R)
    (hz : f 0 ≤ 0) (he : f n ≤ 0)
    (hs : ∀ i, i+1 < n → f (i+1) ≤ (f i + f (i+1+1))/2 + ε)
    {j} (hj : j ≤ n) :
    f j ≤ g.res j * (g.res n - g.res j) * ε := by
  by_contra! h
  obtain ⟨d, ed, hd⟩ : ∃ d > ε, g.res j * (g.res n - g.res j) * d < f j := by
    suffices ∀ a b : g.R, a*ε < b → ∃ d > ε, a*d < b from this _ _ h
    intro a b h
    refine ⟨ε+(b-a*ε)/(1+|a|), ?_, ?_⟩ <;> cash only [h]
  let F (i : ℕˢ) := f i - idx g n i * (g.res n - idx g n i) * d
  have := idx_legal hn
  obtain ⟨i,hi,hmax⟩ := max_exists (f:=F) (by unfold F; legal) hn
  have pos : 0 < F i := (show 0 < F j by unfold F; rw [idx_eq hj]; cash).trans_le (hmax j hj)
  by_cases z : i = 0
  · unfold F at pos; rw [z,idx_zero] at pos; cash only [pos,hz]
  rcases hi.eq_or_lt with e | le
  · unfold F at pos; rw [e,idx_self] at pos; cash only [pos,he]
  obtain ⟨i,rfl⟩ : ∃ k, i=k+1 := by standardize with z; exact ⟨i-1,by omega⟩

  have li : i < n := by standardize with le; omega
  have lhs := hmax i li.le
  have rhs := hmax (i+1+1) (by standardize with le; omega)
  unfold F at lhs rhs
  rw [idx_succ hn le] at rhs
  rw [idx_succ hn li] at lhs rhs
  cash only [lhs,rhs,hs i le,ed]

end OAI.NumberTheory.RankCircuits.Polygon
