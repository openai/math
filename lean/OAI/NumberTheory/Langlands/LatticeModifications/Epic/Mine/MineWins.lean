module

public import OAI.NumberTheory.Langlands.LatticeModifications.PannierMine
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Wins

/-! Reaches = Lower on bids. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine

open Ordinary Filter Capsule
open scoped Ac
variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LengthComplete (C i)] {X : I → Type} {S : Type*} {c : Capsule C X}

abbrev bids (s : Mine c S) (W : I → ℝ) (a : S → ℝ) (i : I) (n : ℕ) :=
  s.bill W a i '' (s.tier i n)

variable {s : Mine c S} {U : UFrame I} {W : I → ℝ} {a : S → ℝ}

lemma catches_iff_hits {p} :
    s.Catches U W a p ↔ Hits U c.mass (s.bids W a) p := by
  unfold Catches Hits bids
  simp only [pass_image]

lemma reaches_iff_lower {r} :
    s.Reaches U W a r ↔ Lower U c.mass c.unit r (s.bids W a) := by
  classical
  rw [lower_iff_wins]
  constructor
  · intro h ε e
    obtain ⟨n,B,b,x,w⟩ := h.pan ε e
    refine ⟨n,B+1,by linarith,?_⟩
    filter_upwards [w] with i h
    exact wins_image.mpr ⟨x i,⟨h.1.1,h.1.2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (c.unit_pos i).le)⟩,h.2⟩
  · intro h ε e
    obtain ⟨n,B,b,w⟩ := h ε e
    refine ⟨n,B,b.le,?_⟩
    filter_upwards [w] with i hi
    obtain ⟨x,⟨m,l⟩,v⟩ := wins_image.mp hi
    refine ⟨Finset.univ.image x.x, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact m j
    · refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (c.mass_pos i).le) l
      exact Finset.card_image_le.trans (by simp)
    · rwa [← x.join_image]

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine
