module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Shops
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard

/-!
Unary and joint guards installed at the Patch.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

variable {L : Patch l}

abbrev Fit.rise (h : L.Fit) : Rise l Unit :=
  Rise.single L.q.shape h.legal.neutral

abbrev Fit.shape (h : L.Fit) : Shape (l.roster Unit) :=
  h.rise.shape h.rise.base

variable {ι : Type*} {y : ℕ → S.QuakeShape} {d δ : ℝ} {r : Station ι l y} {A : Badges}

def Around.guard (a : L.Around d δ r A) (h : L.Fit) :
    h.rise.twin.Guard y A.slots where
  index := Equiv.ofBijective (fun i => ⟨L.slot i.1, by rw [a.slots]; exact L.slot_mem _⟩) (by
    constructor
    · exact fun i j e => Prod.ext (slot_injective h (congrArg Subtype.val e)) (Subsingleton.elim ..)
    · rintro ⟨i,hi⟩
      rw [a.slots] at hi
      rcases Finset.mem_insert.mp hi with rfl|e
      · exact ⟨(false,()), rfl⟩
      · obtain rfl := Finset.mem_singleton.mp e
        exact ⟨(true,()), rfl⟩)
  eq i := (a.shape _ (L.slot_mem _)).symm

@[simp] theorem Around.guard_slot (a : L.Around d δ r A) (h : L.Fit) (i) :
    (a.guard h).slot i = L.slot i.1 := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
