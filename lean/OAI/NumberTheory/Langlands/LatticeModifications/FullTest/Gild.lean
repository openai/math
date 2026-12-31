module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Gilding with approaching (not identical annual) widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter

variable {I : Type} (M : Machine I) (i : I) {p q : Pkt (M.N i) Grade}

def GildUp (f : Mat (M.R i) (M.bench i).A p q) :=
  ∃ (A B D : p.idx → Tokens) (X : p.idx → M.N i)
    (a : Dial M i p A X) (b : Dial M i q B X) (v : ∀ j, EntryCoin M i (D j)),
    (∀ j, 0 ≤ (D j).width) ∧ (∀ j, Mint M i (D j) (v j)) ∧ a.Ink b v f

variable {M}

def Foil (U : UFrame I) {a b} (f : MX M a b) : Prop :=
  ∀ᶠ i in U.f, ∀ j, GildUp M i (f.val i j)

/-- Supported, nonnegative annual word widths converging uniformly to a real
center, positive on at least one color per participating slot; marker
normalization. Used on already-decorated packets. -/
structure Twinkle (s : Station I) (x : Col → ℝ) (m : I → Marker) (a : Batch M.N) : Prop where
  allowed : Allowed s.U s.K s.F a.use
  terms : ∀ᶠ i in s.U.f, ∀ j,
    let t := (a i).term j
    deg (word t) = t.g ∧ s.F.supports (word t).width ∧
    0 ≤ (word t).width ∧ (s.K i).Marked (word t) (m i)
  slots : ∀ᶠ i in s.U.f, (m i).slots = s.F.slots
  widths (c ε) : 0 < ε → ∀ᶠ i in s.U.f, ∀ j,
    |(word ((a i).term j)).widthR c - x c| < ε
  positive (r) : r ∈ s.F.slots → ∃ k, (r,k) ∈ s.F ∧ 0 < x (r,k)
  mass : ∃ R, ∀ᶠ i in s.U.f, weight M a i * s.unit m i ≤ R

class FoilLaw : Prop where
  neutral {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {x m} {a b : Batch M.N} {f : Tape M a b} :
    Aboard s p → Twinkle s x m a → Twinkle s x m b →
    (∀ᶠ i in s.U.f, GildUp M i (f.val i)) → f.Neutral s p

lemma GildUp.heft_eq {i} {p q} {f : Mat (M.R i) (M.bench i).A p q} (h : GildUp M i f) :
    heft M i p = heft M i q := by
  obtain ⟨_,_,_,_,a,b,_,_,_,_⟩ := h
  rw [heft, heft, ← a.idx.sum_comp, ← b.idx.sum_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (M.bench i).rank_eq ((M.bench i).F.iso ((a.pos j).aux.symm.trans (b.pos j).aux))

lemma Foil.rank_eq {U} {a b} {f : MX M a b} (h : Foil U f)
    (k : ∀ i, M.Mask i) :
    rank M U a = rank M U b :=
  congrArg lim (map_congr (h.mono fun _ hi => (hi (k _)).heft_eq))

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
