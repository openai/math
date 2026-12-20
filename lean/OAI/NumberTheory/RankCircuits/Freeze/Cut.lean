module

public import OAI.NumberTheory.RankCircuits.Freeze.Cards

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Spectral
open scoped Surf

variable {E : Env}

abbrev Face (k : ℕ) := Fin (k+1) × Fin 2
abbrev Recto (k : ℕ) := Face k × Face k

namespace Keys

variable {j : Job E}

def duo (k : ℕ) (a b : Board j → j.K) :=
  cell (j.incl ∘ a)^k * cell (j.incl ∘ b)

/-- Cut the ratio of u,v from a cheap box. -/
def Cuts (k : ℕ) (a b c d u v : Board j → j.K) : Prop :=
  Below (cell (j.incl ∘ (u/v))) (duo k a b * duo k c d)

theorem cuts_unary {k : ℕ} {a b u v : Board j → j.K}
    (h : Below (cell (j.incl ∘ (u/v))) (duo k a b)) :
    Cuts k a b 1 1 u v := by
  have e : cell (j.incl ∘ (1 : Board j → j.K)) = 1 := by
    rw [show j.incl ∘ (1 : Board j → j.K) = 1 from funext fun _ => map_one _]
    apply le_antisymm
    · simp [cell,Submodule.span_le]
    · rw [Submodule.one_le]; exact one_mem_cell _
  simpa only [Cuts,duo,e,one_pow,mul_one]

def page (k : ℕ) (a b : Board j → j.K) (i : Face k) :=
  a^i.1.val * b^i.2.val

theorem duo_cards (k : ℕ) (a b : Board j → j.K) :
    duo k a b ≤ cards (fun i => j.incl ∘ page k a b i) := by
  unfold duo
  rw [← pow_one (cell (j.incl ∘ b))]
  refine (mul_le_mul' (cell_pow_le _ _) (cell_pow_le _ _)).trans_eq ?_
  rw [cards_mul]
  congr 1

def pages (k : ℕ) (a b c d : Board j → j.K) (i : Recto k) :=
  page k a b i.1 * page k c d i.2

theorem Cuts.pages {k : ℕ} {a b c d u v : Board j → j.K} (h : Cuts k a b c d u v) :
    Below (cell (j.incl ∘ (u/v))) (cards (fun i => j.incl ∘ pages k a b c d i)) := by
  refine Below.trans h (.of_le ((mul_le_mul' (duo_cards ..) (duo_cards ..)).trans_eq ?_))
  rw [cards_mul]
  congr 1

end Keys

@[internal] def Cut (k : ℕ) (a b c d u v : Wave E) : Prop :=
  ★(Keys.Cuts k a b c d u v)

@[internal] def paper (k : ℕ) (a b c d : Wave E) : fixed (Recto k) ⟶ᵢ Wave E :=
  ★(Keys.pages k a b c d)

variable {k : ℕ} {a b c d u v : Wave E}

theorem Cut.dealt (h : Cut k a b c d u v) :
    Dealt (paper k a b c d) u v := by
  standardize with h
  exact h.pages

theorem paper_eq (i : Recto k) :
    paper k a b c d (std i) =
      (a ^ i.1.1.val * b ^ i.1.2.val) * (c ^ i.2.1.val * d ^ i.2.2.val) := by
  standardize; rfl

theorem paper_buoy (ha : Buoy a) (hb : Buoy b) (hc : Buoy c) (hd : Buoy d) (i : Recto k) :
    Buoy (paper k a b c d (std i)) := by
  rw [paper_eq]
  exact ((ha.pow _).mul (hb.pow _)).mul ((hc.pow _).mul (hd.pow _))

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
