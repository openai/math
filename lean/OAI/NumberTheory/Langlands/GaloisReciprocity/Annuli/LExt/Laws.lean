module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

abbrev whole : K.G → WithTop ℝ := Ram.contact (K := ℚ_[p]) (L := K)

/-- Capped contact at cost c. -/
def cap (c : ℝ) (i : K.G) := Ram.clip (K.ht c) (K.whole i)

abbrev left (c : ℝ) : Subgroup K.G := Ram.upper ℚ_[p] K (c-1)

class Theory (p : ℕ) [Fact p.Prime] : Prop where
  sum_cap (K : LExt p) {c : ℝ} (hc : 0 ≤ c) : ∑ᶠ i, K.cap c i = c
  proj_left (K : LExt p) (c : ℝ) :
    (AbsGal.upper ℚ_[p] (c - 1)).map K.proj = K.left c
  proj_cut (K : LExt p) (c : ℝ) : (cut p c).map K.proj = K.tail c
  jump (c : ℕ) (hc : 1 < c) (N : ℕ) :
    ∃ K : LExt p, K.tail c = ⊥ ∧ N ≤ Nat.card (K.left c)
  displacement (K : LExt p) {π : K} (hπ : IsUnif π) {i : K.G} (hi : i ∈ K.tail 0) :
    Ram.depth ℚ_[p] (i π - π) = K.whole i

export Theory (sum_cap proj_left proj_cut jump displacement)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt
