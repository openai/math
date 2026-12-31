module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stem

/-!
# Compact fitting with pre-angle tests

An edge supplies an ambit of stems on target, mirrored at source.
Both stems come from the same ledger and have the same aux and offsets.
This is bookkeeping, not a CM estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {J I : Type} {p q : Nat.Primes} {l : S.Scope p} {m : S.Scope q}
  (M : S.Maple J) (B : Finset Nat.Primes) {u : Filter I}
  (s : l.Rigging J I) (t : m.Rigging J I)

def menu (K : Set S.Dot) (i : I) (d : S.Dot) : Prop :=
  ∃ h, S.Writable B h ∧ s.label M i h ∈ K ∧ t.label M i h = d

variable {M B s t}

lemma Shares.ambit (hc : M.Shares B u s t) : m.Ambit u (M.menu B s t) := by
  intro K hK
  obtain ⟨L,hL,e⟩ := hc K hK
  refine ⟨L,hL,e.mono ?_⟩
  intro i hi d hd U hU
  obtain ⟨h,hh,g,j,y,v,r⟩ := hi d hd U hU
  exact ⟨j,y,v,h,hh,g,r⟩

lemma mirror (K : Set S.Dot) (Y : I → S.Stem)
    (hy : ∀ᶠ i in u, M.menu B s t K i (Y i).d) :
    ∃ X : I → S.Stem, ∃ h : I → S.Ink,
      (∀ i, (X i).offset = (Y i).offset) ∧
      (∀ i, (X i).aux = (Y i).aux) ∧
      (∀ i, s.label M i (h i) = (X i).d) ∧
      ∀ᶠ i in u, S.Writable B (h i) ∧ (X i).d ∈ K ∧ t.label M i (h i) = (Y i).d := by
  classical
  let h i := if e : M.menu B s t K i (Y i).d then e.choose else 1
  refine ⟨fun i => { Y i with d := s.label M i (h i) }, h,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, hy.mono ?_⟩
  intro i hi
  change S.Writable B (h i) ∧ s.label M i (h i) ∈ K ∧ _
  rw [show h i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec
