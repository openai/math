module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap

/-!
# Wasted rank in insertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

open Supply Insert

variable {E : N}

/-- Shortfall of a cut (in rank units). -/
def shortfall (A : G.Cut X) :=
  (G.size (⊤ : G.Cut X) - G.size A) / G.W

/-- Wasted rank applying an offer through this cut. -/
def waste (f : Mor (X ⊗ₒ Y) Z) (S : G.Cut (Y ⊗ₒ E)) :=
  G.rank X - G.offer E S f ⊥ / G.W

lemma shortfall_top (X) : G.shortfall (⊤ : G.Cut X) = 0 := by simp [shortfall]

lemma shortfall_le (A : G.Cut X) (e : ℝ) :
    G.shortfall A ≤ e ↔ G.size (⊤ : G.Cut X) - G.size A ≤ G.W * e := by
  rw [shortfall, div_le_iff₀ G.pos, mul_comm]

lemma shortfall_gap (A : G.Cut X) :
    G.shortfall A = gap ⊤ A / G.W := by rw [G.gap_join, top_sup_eq]; rfl

lemma size_map_bot_cost (A : G.Cut X) (p : Mor X Y) :
    G.size (G.map p A) = G.cost A p ⊥ := by
  rw [G.cost_gap, G.gap_join, sup_bot_eq, G.size_bot, sub_zero]

lemma deficit_eq (p : Mor X Y) :
    G.counter.deficit p = G.shortfall (G.map p ⊤) := by
  rw [shortfall, G.size_top, sub_div, mul_div_cancel_left₀ _ G.pos.ne',
    G.size_map_bot_cost]; rfl

/-- Full range. -/
def Full (p : Mor X Y) := G.map p ⊤ = ⊤

lemma full_split (p : Mor X Y) (q : Mor Y X) (h : q ≫ₐ p = aid _) :
    G.Full p := by
  apply top_unique
  conv_lhs => rw [← G.map_aid ⊤, ← h, G.map_seq]
  exact G.map_mono _ le_top

lemma full_ok_none {p : Mor X Y} (h : OK G.counter none p) : G.Full p := by
  rcases h with ⟨q,h⟩|⟨_,eq,_⟩
  · exact G.full_split _ _ h
  · cases eq

lemma shortfall_ok {p : Mor X Y} {t : ℝ} (ht : 0 ≤ t) (h : OK G.counter (some t) p) :
    G.shortfall (G.map p ⊤) ≤ t := by
  rcases h with ⟨q,h⟩|⟨_,eq,d⟩
  · have k := G.full_split _ _ h
    unfold Full at k
    rwa [k, G.shortfall_top]
  · cases eq
    rwa [← G.deficit_eq]

lemma full_iso {p : Mor X Y} (hp : p.IsIso) : G.Full p := G.map_top hp

variable {G} {p : Mor X Y}

lemma Full.eq (h : G.Full p) : G.map p ⊤ = ⊤ := h

lemma Full.seq {q : Mor Y Z} (h : G.Full p) (k : G.Full q) :
    G.Full (p ≫ₐ q) := by rw [Full, G.map_seq, h.eq, k.eq]

lemma Full.wr (h : G.Full p) (E : N) : G.Full (p ▷ₐ E) := by
  rw [Full, ← G.wr_top, G.map_wr, h.eq, G.wr_top]

lemma Full.image (h : G.Full p) (B) : G.map p (G.comap p B) = B := by
  rw [← top_inf_eq (G.comap p B), G.map_inf_comap, h.eq, top_inf_eq]

lemma Full.shortfall_comap (h : G.Full p) (B) :
    G.shortfall (G.comap p B) = G.shortfall B := by
  rw [G.shortfall_gap, G.shortfall_gap, ← G.cost_gap_comap, G.cost_gap, h.eq]

lemma Full.shortfall_map (h : G.Full p) (A) :
    G.shortfall (G.map p A) ≤ G.shortfall A := by
  rw [G.shortfall_gap, G.shortfall_gap, ← h.eq]
  exact div_le_div_of_nonneg_right (G.gap_map ..) G.pos.le

lemma Market.loss_one [RotorKit.{0,0}] (h : G.Market)
    (f : Mor (X ⊗ₒ Y) Z) {P : N} (p : Mor P (Y ⊗ₒ E))
    {v : Spigot P} (hv : v.Rotor G.rank) :
    G.counter.loss (one f (through p v.val)) ≤ G.waste f (G.map p ⊤) := by
  rw [Cost.loss, waste]
  have q : G.counter.rank (X ⊗ₒ v.carrier) = G.rank X := by
    change G.rank _ = _
    rw [G.isRank.tensor, hv.rank, mul_one]
  exact sub_le_sub q.le (h.through_le f p hv)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
