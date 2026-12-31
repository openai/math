module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Weights of bank copies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Finset

namespace Bank

theorem sum_copies (s : Scale) (m : Marker) (b : Bank) (f : Fin b.n → ℝ) :
    ∑ j : b.Copies s m, f j.1 = ∑ j, (b.copies s m j : ℝ) * f j := by
  rw [Fintype.sum_sigma]
  simp

def payout (b : Bank) (s : Scale) (m : Marker) : ℝ :=
  ∑ j : b.Copies s m, s.unit (b.mark j.1)

theorem copies_le (b : Bank) (s : Scale) (m : Marker) (j) :
    (b.copies s m j : ℝ) * s.unit (b.mark j) ≤ s.unit m / b.n := by
  rw [← le_div_iff₀ (s.unit_pos _), div_div]
  have p := s.unit_pos m
  have := s.unit_pos (b.mark j)
  exact Nat.floor_le (by positivity)

theorem payout_le (b : Bank) (s : Scale) (m : Marker) :
    b.payout s m ≤ s.unit m := by
  unfold payout
  rw [sum_copies s m b (fun j => s.unit (b.mark j))]
  refine le_trans (sum_le_sum (fun j _ => copies_le b s m j)) ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : (b.n:ℝ) = 0
  · rw [h,zero_mul]
    exact (s.unit_pos _).le
  · rw [mul_div_cancel₀ _ h]

theorem copies_add_one (b : Bank) (s : Scale) (m : Marker) (j) :
    s.unit m / b.n ≤ (b.copies s m j : ℝ) * s.unit (b.mark j) + s.unit (b.mark j) := by
  rw [← add_one_mul, ← div_le_iff₀ (s.unit_pos _),div_div]
  exact (Nat.lt_floor_add_one _).le

theorem payout_sub {b : Bank} (p : 0 < b.n) (s : Scale) (m : Marker) :
    s.unit m - b.payout s m ≤ b.ratio s m * s.unit m := by
  rw [ratio,div_mul_cancel₀ _ (s.unit_pos _).ne',sub_le_iff_le_add',payout,sum_copies s m b (fun j => s.unit (b.mark j)),
    ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum (fun j _ => copies_add_one b s m j))
  simp [mul_div_cancel₀ _ (show (b.n:ℝ) ≠ 0 by positivity)]

theorem sum_le {b : Bank} {s : Scale} {m : Marker} {f : b.Copies s m → ℝ} {ε : ℝ}
    (e : 0 ≤ ε) (h : ∀ j, f j ≤ ε * s.unit (b.mark j.1)) :
    ∑ j, f j ≤ ε * s.unit m := by
  refine le_trans (sum_le_sum fun j _ => h j) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (payout_le _ _ _) e

/-- Sum of a family of costs keeping a main term. -/
theorem sum_ge {b : Bank} {s : Scale} {m : Marker} {f : b.Copies s m → ℝ} {x K ε : ℝ}
    (p : 0 < b.n) (k : x ≤ K) (k0 : 0 ≤ K) (e : 0 ≤ ε)
    (h : ∀ j, x * s.unit (b.mark j.1) - f j ≤ ε * s.unit (b.mark j.1)) :
    x * s.unit m - ∑ j, f j ≤ (ε + K * b.ratio s m) * s.unit m := by
  have a := sum_le e h
  rw [sum_sub_distrib, ← mul_sum, ← payout] at a
  have b' := mul_le_mul k (payout_sub p s m) (sub_nonneg_of_le (payout_le b s m)) k0
  linarith

end Bank

variable {A C : Tokens} {F : Face} {K : Kit} {R R' : ℝ} {m : Marker}

theorem Tokens.widthR_union (h : Disjoint A C) :
    widthR (A ∪ C) = A.widthR + C.widthR := by
  ext; simp [widthR,width_union h]

theorem Marker.widthR (m : Marker) : m.word.widthR = 0 := by
  ext; simp [Tokens.widthR,width]

theorem Box.mono (a : Box F K R A) (h : R ≤ R') : Box F K R' A :=
  {a with bound := fun c => (a.bound c).trans h}

theorem TestWord.mono (a : TestWord F K R A m) (h : R ≤ R') :
    TestWord F K R' A m :=
  {a with toBox := a.toBox.mono h}

theorem Box.widthR_nonneg (a : Box F K R A) : 0 ≤ A.widthR :=
  fun c => Rat.cast_nonneg.mpr (a.nonneg c)

theorem Box.union (a : Box F K R A) (c : Box F K R' C) (h : Disjoint A C) :
    Box F K (R+R') (A ∪ C) := by
  refine ⟨union_subset a.valid c.valid,a.fits.union c.fits,?_,?_,?_⟩
  · rw [Tokens.width_union h]
    intro d n
    simp [a.supp d n,c.supp d n]
  · rw [Tokens.width_union h]
    exact fun d => add_nonneg (a.nonneg d) (c.nonneg d)
  · rw [Tokens.widthR_union h]
    exact fun d => add_le_add (a.bound d) (c.bound d)

theorem TestWord.union (a : TestWord F K R A m) (c : Box F K R' C) (h : Disjoint A C)
    (e : K.Before C m.word) : TestWord F K (R+R') (A ∪ C) m :=
  ⟨a.toBox.union c h, a.marked.union e,a.slots⟩

namespace Bank.Fits

variable {b : Bank} (h : b.Fits K C m)

include h

theorem marked (a : Box F K R A) (c : TestWord F K R' C m)
    (e : K.Before A b.union) (j : Fin b.n) :
    TestWord F K R (A ∪ b.word j) (b.mark j) := by
  have r : K.Before A (b.word j) := e.mono Subset.rfl (b.subset _)
  refine ⟨?_,r.marked,h.1.trans c.slots⟩
  have s := (b.subset j).trans h.2.1
  refine (a.union (R' := 0) ?_ r.disjoint).mono (by simp)
  refine ⟨s.trans c.valid,c.fits.mono s,?_,?_,?_⟩
  all_goals simp [Bank.word,Marker.width, Marker.widthR,Face.supports]

theorem total (a : Box F K R A) (c : TestWord F K R' C m) (d : Disjoint A C)
    (e : K.Before A b.union) (n : 0 < b.n) :
    TestWord F K (R+R') (A ∪ C) m := by
  rw [add_comm,union_comm]
  refine c.union a d.symm ?_
  intro t ta u mu
  have n : b.union.Nonempty := by
    obtain ⟨s,ss,-⟩ := Marker.mem_word.mp mu
    have k : s ∈ (b.mark ⟨0,n⟩).slots := h.1.symm ▸ ss
    exact ⟨_,b.subset _ (Marker.token_mem k)⟩
  exact e.trans h.2.2 n _ ta _ mu

end Bank.Fits
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
