module

public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.Bundle

/-! # Return leg pullback squares -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

namespace returnLeg

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {T : Space k} (w : List (Step n E)) (l : ℕ∞) (i o : T ⟶ latSpace p k n E)

/-- Forget the clutch. -/
def drop : returnLeg w l i o ⟶ pb (chain.src p k w) i :=
  pb.lift (path ..) (base ..) src

@[reassoc (attr := simp)] lemma drop_fst :
    drop w l i o ≫ pb.fst .. = path .. := rfl

@[reassoc (attr := simp)] lemma drop_snd :
    drop w l i o ≫ pb.snd .. = base .. := rfl

def lattices :
    pb (chain.src p k w) i ⟶ latSpace p k n E ×ₛ latSpace p k n E :=
  prod.lift (pb.snd .. ≫ o) (pb.fst .. ≫ chain.tgt ..)

@[reassoc (attr := simp)] lemma lattices_fst :
    lattices w i o ≫ prod.fst = pb.snd .. ≫ o := rfl

@[reassoc (attr := simp)] lemma lattices_snd :
    lattices w i o ≫ prod.snd = pb.fst .. ≫ chain.tgt .. := rfl


lemma isPullback_drop :
    IsPullback (clutch w l i o) (drop ..) (isoJet.ends ..) (lattices w i o) := by
  refine .mk' (by apply prod.hom_ext <;> simp) ?_ ?_
  · intro X f g hc hd
    exact hom_ext (congrArg (· ≫ pb.snd ..) hd) (congrArg (· ≫ pb.fst ..) hd) hc
  · intro X c d h
    exact ⟨lift (d ≫ pb.snd ..) (d ≫ pb.fst ..) c
      (by simp [pb.condition]) (congrArg (· ≫ prod.fst) h) (congrArg (· ≫ prod.snd) h),
      rfl, rfl⟩

variable {l} {m : ℕ∞}

@[reassoc (attr := simp)] lemma lower_drop (h : m ≤ l) :
    lower w i o h ≫ drop .. = drop .. := rfl

lemma isPullback_lower (h : m ≤ l) :
    IsPullback (clutch w l i o) (lower w i o h) (isoJet.lower h) (clutch w m i o) := by
  refine .of_bot ?_ (lower_clutch w i o h).symm (isPullback_drop ..)
  rw [lower_drop, isoJet.lower_ends]
  exact isPullback_drop ..

end returnLeg
end OAI.NumberTheory.Langlands.LatticeModifications
