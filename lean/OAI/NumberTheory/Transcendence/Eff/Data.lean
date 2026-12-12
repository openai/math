module

public import OAI.NumberTheory.Transcendence.Eff.Core

/-!
# Standard representations and tasks

Products and dependent pairs componentwise; subtypes via ambient;
lists via length and indexed access.

`enumerate α` asks for a description of a type as effectively enumerable.
It supports semidecidable existential quantification and search.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v
variable {α : Type u} {β : Type v}

/-- Represent elements of α as elements of β. -/
@[implicit_reducible] def ERep.via {α : Sort u} {β : Sort v} [ERep β] (f : α → β) : ERep α :=
  ⟨fun x => getE (f x)⟩

/-- Quotient representation. -/
@[implicit_reducible] def ERep.image {α : Sort u} {β : Sort v} [ERep α] (f : α → β) : ERep β :=
  ⟨fun y => FIND x, f x = y⟩

instance repProd [ERep α] [ERep β] : ERep (α × β) :=
  ⟨fun p => getE p.1 ∧ₑ getE p.2⟩

instance repSubtype [ERep α] {p : α → Prop} : ERep (Subtype p) :=
  .via Subtype.val

instance repSigma {β : α → Type v} [ERep α] [∀ x, ERep (β x)] :
    ERep (Σ x : α, β x) :=
  ⟨fun p => getE p.1 ∧ₑ getE p.2⟩

instance repBool : ERep Bool := .via Bool.toNat

instance repPUnit : ERep PUnit.{u+1} := ⟨fun _ => idleE⟩

instance repEmpty : ERep Empty := ⟨fun _ => idleE⟩

instance repPEmpty : ERep PEmpty.{u+1} := ⟨fun _ => idleE⟩

instance repULift [ERep α] : ERep (ULift.{v} α) := .via ULift.down

instance repOption [ERep α] : ERep (Option α) :=
  ⟨fun o => getE o.isSome ∧ₑ ALL h, getE (o.get h)⟩

instance repSum [ERep α] [ERep β] : ERep (α ⊕ β) :=
  .via fun s => (s.getLeft?, s.getRight?)

instance repFin (n : ℕ) : ERep (Fin n) := .via Fin.val

instance repList [ERep α] : ERep (List α) :=
  .via fun l => (⟨l.length, l.get⟩ : (Σ n : ℕ, Fin n → α))

instance repInt : ERep ℤ := .via (fun z => (z.toNat, (-z).toNat))

instance repRat : ERep Rat := .via fun q => (q.num, q.den)

instance repMultiset [ERep α] : ERep (Multiset α) :=
  .image (fun l : List α => (l : Multiset α))

instance repFinset [ERep α] : ERep (Finset α) :=
  .via Finset.val

/-- Give an enumeration of α, allowing blanks (with emptiness of each slot
decidable). Each nonblank slot names one or more elements of α; the same
representation has to work for all elements named there. -/
def enumerate (γ : Sort u) [ERep γ] : ETask :=
  SOME p : ℕ → γ → Prop,
    ensureE (∀ x, ∃ n, p n x) (
      getE (fun n => ∃ x, p n x) ∧ₑ
      (INPUT n, ALL (x : γ) (_ : p n x), getE x))

/-- Produce a list of all elements (possibly with duplicates). -/
def listAll (α : Type u) [ERep α] : ETask :=
  FIND l : List α, ∀ x, x ∈ l

def decEqE (γ : Type u) [ERep γ] : ETask := getE (@Eq γ)

def semiEqE (γ : Type u) [ERep γ] : ETask := getE (fun x y : γ => semi (x = y))

end OAI.NumberTheory.Transcendence.Effective
