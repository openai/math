module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Hosts

/-!
# Joint marking: a stage on every open
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocal

open CategoryTheory.Langlands

open ArithmeticShtukas Cyc EN

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
  {G : Geo K} {r : KitRep K (FB C)}

def Playbill (a : Vocal r G) (q : Choir R G p) (M : Mixer p C) : Prop :=
  ∀ U, IsOpen U → U ⊆ punct p →
    ∃ T, a.Stage q T ∧ T.U = U ∧ T.study.Admissible ∧ U ⊆ T.study.region ∧
      T.study.RegOn U id ∧ ∃ g ≤ T.gens U, M.watch U g ∧ a.Motions q T.study U g

lemma Playbill.hosts {a : Vocal r G} {q : Choir R G p} {M : Mixer p C}
    (h : a.Playbill q M) : a.Hosts q M := by
  intro U o p
  obtain ⟨T, _, _, _, i, r, g, _, w, m⟩ := h U o p
  exact ⟨T.study,g,i,r,w,m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Vocal
