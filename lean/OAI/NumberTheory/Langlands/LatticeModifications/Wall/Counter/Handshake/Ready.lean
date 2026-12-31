module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Home

/-! # Payment moves -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open _root_.CategoryTheory Limits DG Test Collapse Lab
open scoped NNRat

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)
    (T : Test Q.ι) (m : Q.E → T.Push)

variable {Q T m} {n : ℕ} (h : Q.Handshake T m n)
    {C : DGCat.{0}} [Stable C] {P : Price C.triCat}

namespace Handshake

open Covenant

variable [PushLaw]

omit [Finite σ] [Stable C] in
lemma plays (d : Q.E) :
    T.Plays (m d).core ((m d).mark C) where
  iso _ := ⟨Iso.refl _⟩
  knock X z := by
    rw [Push.arrow_mark] at z
    have aux {D : Type} [Category D] [HasZeroMorphisms D] {a b c : D}
        (f : a ⟶ b) [Epi f] {g : b ⟶ c} (e : f ≫ g = 0) : g = 0 := by
      rw [← cancel_epi f,e,comp_zero]
    exact aux _ z

include h

lemma moves (d : Q.E) :
    T.Moves (m d).core.T (Q.desk.v d) :=
  fun t one => ⟨_,(h.rank d t).trans one,h.label d t,
    ⟨(m d).move.lift_gen.some.app t⟩⟩

variable (P) (a : T.Feasible C)

lemma flat (q : ℚ≥0) (X) :
    Nonempty (X ≅ ((cash Q T m P a).mark (q • Q.costs.scalar)).obj X) := by
  obtain ⟨η,v⟩ := h.scalar q
  exact (PushLaw.undo _ η v C X).1.map Iso.symm

lemma over : ∃ k : ℕ, 0 < k ∧ ∀ X,
    ((cash Q T m P a).mark (k • Q.costs.scalar)).arrow X = 0 := by
  obtain ⟨k,g,η,v,z⟩ := h.top
  exact ⟨k,g,fun X => (PushLaw.undo _ η v C X).2 z⟩

variable [SlabLaw] [TariffLaw] {P}

lemma ready (p : P.Complete) : (cash Q T m P a).Ready n where
  direction := h.healthy.valid
  bench := h.bench a p
  law := h.law.mark C
  moves d := h.cast P a (fun _ b => ((m d).mark C).Translates b _)
    ((h.rich.slabs p).translates (h.moves d) (plays d))
  top X := by
    obtain ⟨k,g,z⟩ := h.over P a
    exact ⟨k,g,z X⟩

end Handshake

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
