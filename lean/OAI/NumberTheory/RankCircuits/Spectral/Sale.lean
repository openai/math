/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Shares

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Sale

open Pattern Bank
variable {X C A B I K : Type} [Field K] {φ : K →+* ℂ}

/-- All shifted reciprocals on a tuple (plus one). -/
def rolled (a : A → X → K) (t : A → ℕ) : Unit ⊕ A → X → K :=
  Sum.elim (fun _ => 1) (fun i => (a i + (fun _ => (t i : K)))⁻¹)

lemma pays_iff [Fintype A] [Fintype B] {c : X → C}
    {a : A → X → K} {d : B → X → K} :
    Pays φ c a d ↔ Below (∏ i, cell (φ ∘ a i))
      ((∏ i, cell (φ ∘ d i)) * sheets φ (patches K c)) := by
  rw [← sheets_word, ← sheets_word, ← sheets_overlays]
  refine ⟨?_, ReadsWith.of_below (one_mem_sheets_word φ a)⟩
  rintro ⟨k,n,-,h⟩
  apply Below.of_span n
  rintro _ ⟨s,rfl⟩
  exact h s

private lemma cell_shift {u : X → K} {n : ℕ}
    (h : ∀ x, u x + n ≠ 0) :
    Below (cell (φ ∘ ((u + (fun _ => (n : K)))⁻¹))) (cell (φ ∘ u)) := by
  let v := φ ∘ (u + (fun _ => (n : K)))
  have hn (x) : v x ≠ 0 := ((map_ne_zero φ).mpr (h x))
  refine below_cell.mpr ⟨v,hn,?_,?_⟩
  · rw [show v = φ ∘ u + (n:ℂ) • (1 : X → ℂ) by funext; simp [v]]
    exact Submodule.add_mem _ (mem_cell _) (Submodule.smul_mem _ _ (one_mem_cell _))
  · rw [show v * (φ ∘ ((u + (fun _ => (n : K)))⁻¹)) = 1 by
      funext x
      change v x * φ ((u x + n)⁻¹) = 1
      rw [map_inv₀]; exact mul_inv_cancel₀ (hn x)]
    exact one_mem_cell _

private lemma rolled_below [Fintype A] {a : A → X → K} {t : A → ℕ}
    (h : ∀ i x, a i x + t i ≠ 0) :
    Below (sheets φ (rolled a t)) (∏ i, cell (φ ∘ a i)) := by
  let b := fun i => (a i + (fun _ => (t i : K)))⁻¹
  have g : sheets φ (rolled a t) ≤ sheets φ (word b) := by
    refine cards_le.mpr ?_
    rintro (_|i)
    · convert one_mem_sheets_word φ b using 1
      funext; simp [rolled]
    · have c := mem_cards (fun r => φ ∘ word b r) (fun j => j=i)
      rw [word_one] at c
      exact c
  refine (Below.of_le g).trans ?_
  rw [sheets_word]
  exact Below.prod fun i _ => cell_shift (h i)

/-- Binary shares of the repetitions. -/
def keys (n : ℕ) (k : I → ℕ) (d : I → X → K) (q : I × Fin n) : X → K :=
  d q.1 ^ share (k q.1) q.2.val

private lemma share_keys {n k : ℕ} (lt : k < 2 ^ n) (u : X → K) :
    cell (φ ∘ u) ^ k ≤
      ∏ i : Fin n, cell (φ ∘ (u ^ share k i.val)) := by
  classical
  let b (i : Fin n) := u ^ share k i.val
  rw [← sheets_word φ b]
  refine (cell_pow_le_sheets φ u k).trans (cards_le.mpr fun j => ?_)
  obtain ⟨r,e⟩ := split_share lt (Nat.le_of_lt_succ j.isLt)
  dsimp only
  rw [show u ^ j.val = word b r by
    rw [word,finprod_eq_prod_of_fintype,← e,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by by_cases h : r i <;> simp [b,h]]
  exact mem_cards _ _

def window (c : X → C) (y : I → X → K) :=
  score c (fun _ : Unit => 1) y (fun _ => True)

private lemma window_sheets [Fintype I] (c : X → C) (y : I → X → K) :
    (∏ i, cell (φ ∘ y i)) * sheets φ (patches K c) ≤ sheets φ (window c y) := by
  rw [window, score, show stamp y (fun _ => True) = word y by
    funext; simp [stamp], sheets_overlays, sheets_overlays,sheets_word]
  refine le_trans (one_mul _).symm.le (mul_le_mul' (Submodule.one_le.mpr ?_) le_rfl)
  rw [sheets]
  convert mem_cards (fun _ : Unit => φ ∘ (1 : X → K)) () using 1
  funext; simp

def stack (k : I → ℕ) (d : I → X → K) (p : Σ i, Fin (k i)) := d p.1

/-- Shifted reciprocals of demand letters can be bought jointly
as fractions of the compressed word system. -/
theorem sale [Fintype A] [Fintype I] {c : X → C} {k : I → ℕ}
    {a : A → X → K} {d : I → X → K} {t : A → ℕ}
    (p : Pays φ c a (stack k d)) (h : ∀ i x, a i x + t i ≠ 0)
    {n : ℕ} (lt : ∀ i, k i < 2 ^ n) :
    ReadsWith φ (rolled a t)
      (window c (keys n k d)) (window c (keys n k d)) := by
  refine ReadsWith.of_below ?_ ((rolled_below h).trans
    ((pays_iff.mp p).trans (Below.of_le (le_trans ?_ (window_sheets c (keys n k d)))) ))
  · convert mem_cards (fun j => φ ∘ rolled a t j) (.inl ()) using 1
    funext; simp [rolled]
  · rw [Fintype.prod_prod_type,Fintype.prod_sigma]
    refine mul_le_mul' (Finset.prod_le_prod (fun i _ => ?_)) le_rfl
    simpa [stack,keys] using share_keys (φ:=φ) (lt i) (d i)

theorem pays_merge [Fintype A] [Fintype B] [Fintype I] {c : X → C}
    {k : I → ℕ} {l : B → ℕ} {a : A → X → K} {d : I → X → K} {e : B → X → K}
    (p : Pays φ c a (Sum.elim (stack k d) (stack l e))) :
    Pays φ c a (stack (Sum.elim k l) (Sum.elim d e)) := by
  rw [pays_iff,Fintype.prod_sum_type] at p
  rw [pays_iff,Fintype.prod_sigma,Fintype.prod_sum_type]
  rw [Fintype.prod_sigma,Fintype.prod_sigma] at p
  exact p

end OAI.NumberTheory.RankCircuits.Spectral.Sale
