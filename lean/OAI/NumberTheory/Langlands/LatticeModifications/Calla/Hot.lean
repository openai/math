module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster

/-!
# A core badge is fastest
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply

variable {I : Type}

abbrev micro (z : I → Badge → ℕ) (a : Badge) (i : I) : Micro :=
  zoomMicro (z i a)

abbrev Fast (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) (a : Badge) : Prop :=
  FastestChip U A Badge.chip (micro z) a

def Hot (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) : Prop :=
  ∃ t m n c q, Fast U A z (Request.core t m n c q).badge

lemma Hot.nonempty {U : UFrame I} {A : Badges} {z : I → Badge → ℕ} (h : Hot U A z) :
    A.Nonempty :=
  let ⟨_,_,_,_,_,f⟩ := h
  ⟨_,f.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
