module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder

/-!
# Fair pricing for packets

Even through arbitrary split vacua between broad-width stamped
words: not assuming the particular mint recipe, nor positive
(actual) widths of the insertion fee, nor diagonal form. Retain
the marker, a common width limit and actual-width floor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Potential split: termwise subword with same auxiliary. -/
def Splits (U : UFrame I) (a b : Batch M.N) : Prop :=
  ∀ᶠ i in U.f, ∃ e : (a i).idx ≃ (b i).idx, ∀ j,
    word ((a i).term j) ⊆ word ((b i).term (e j)) ∧
    ((a i).term j).aux = ((b i).term (e j)).aux

/-- Payment, and full price equality for isomorphisms. -/
def Fair (s : Station I) (x : Qty) (y : Col → ℝ)
    (m : I → Marker) (P : Plate p) : Prop :=
  ∀ {a b} (f : Tape M a b), Spark s x y m a → Spark s x y m b →
    f.Sends s P P ∧ (f.Neutral s p → f.Fills s P P)

abbrev coord (y : Qty) : Col → ℝ := fun c => y c

def CostsLength (p : Lamps M) : Prop :=
  ∀ i (X : (p i).C), (p i).ν X = len _ X

class FairLaw : Prop where
  fair {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {y m} {P : Plate p} :
    Aboard s p → CostsLength p → s.F.White y → Squeeze s y y P P →
    Fair s y (coord y) m P
  fair_padded {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {r : ℚ} {x y m} {P Q : Plate p} :
    let t := {s with pad := r}
    Aboard s p → CostsLength p → s.F.White y → Squeeze s y y P P →
    0 ≤ r → x ≤ y →
    Gleam s y (coord y) m P Q → Cinder t x (coord y) m Q →
    Fair t x (coord y) m Q

/-- Same economic apparatus, with padding. -/
theorem aboard_pad {s : Station I} (h : Aboard s p) {r : ℚ} (hr : 0 ≤ r) :
    Aboard {s with pad := r} p := by
  refine ⟨⟨⟨h.stock, hr, h.trim, ?_⟩, h.furnished, h.bound, h.positive⟩, h.full⟩
  intro w wF wn A sp
  obtain ⟨Y, spY, z, e⟩ := h.refills w wF wn A sp
  exact ⟨Y, spY, ⟨z.allowed, z.terms, z.trim, z.width⟩, e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
