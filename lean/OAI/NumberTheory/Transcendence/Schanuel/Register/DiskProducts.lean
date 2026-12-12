module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ProductMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscOperations

/-!
Disc and Register products. Includes Growth object product induction for family properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Growth

open LimitState
open scoped Alphabet

variable [StateSpace.Facts]

section

variable {ι : Type*} {B : ScaledFamily ι}

theorem prod_family {Z : Type*}
    (P : ∀ {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)], (Z → LimitState B X) → Prop)
    (cold : ∀ {X} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)],
      P (fun _ => anchor B X 0))
    (pair : ∀ {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
      {x : Z → LimitState B X} {y : Z → LimitState B Y},
      P x → P y → P (fun z => pack (x z) (y z)))
    (run : ∀ {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
      {x : Z → LimitState B X} (e : ∀ i, X i ≃+ Y i),
      P x → P (fun z => relabel (fun i => (e i).toEquiv) (x z)))
    {J : Type} [fj : Finite J] {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
    [∀ j i, Alphabet (X j i)]
    {x : ∀ j, Z → LimitState B (X j)} (h : ∀ j, P (x j)) :
    P (fun z => packPi (fun j => x j z)) := by
  induction J, fj using Circuit.nary_induction_fin with
  | empty =>
    convert cold (X := fun i => ∀ j, X j i) using 1
    funext z
    rw [← packPi_anchor, packPi_inj]
    exact fun j => isEmptyElim j
  | peel J j ih =>
    rw [funext (fun z => packPi_splitAt (fun k => x k z) j)]
    exact run (fun i => (Circuit.peelAdd j (fun k => X k i)).symm)
      (pair (h j) (ih (X := fun k => X k) (x := fun k => x k) fun k => h k))

variable {J : Type} [Finite J] {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
  [∀ j i, Alphabet (X j i)]
variable {K : Type*} [TopologicalSpace K]

theorem HasContinuousRep.packPi {x : ∀ j, (ι → K) → LimitState B (X j)} (h : ∀ j, HasContinuousRep (x j)) :
    HasContinuousRep (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family HasContinuousRep ((HasContinuousRep.const (band_anchor B _ le_rfl zero_le_one)))
    HasContinuousRep.pack (fun _ hx => hx.relabel (.addEquiv _)) h

theorem Disc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, Disc (x j)) :
    Disc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family Disc ((Disc.const (band_anchor B _ le_rfl zero_le_one)))
    Disc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

theorem SubDisc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, SubDisc (x j)) :
    SubDisc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family SubDisc ((Disc.const (band_anchor B _ le_rfl zero_le_one)).subDisc)
    SubDisc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

theorem SuperDisc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, SuperDisc (x j)) :
    SuperDisc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family SuperDisc ((Disc.const (band_anchor B _ le_rfl zero_le_one)).superDisc)
    SuperDisc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

end

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ}
variable {K : Type*} [TopologicalSpace K]

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem HasContinuousRep.reindex {x : (ι → K) → Register B n α}
    (h : HasContinuousRep x) :
    HasContinuousRep (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem HasContinuousRep.conj {x : (ι → K) → Register B n α}
    (h : HasContinuousRep x) : HasContinuousRep (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

theorem Disc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : Disc x) :
    Disc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem Disc.conj {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : Disc x) : Disc (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

theorem SubDisc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SubDisc x) :
    SubDisc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem SubDisc.conj {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SubDisc x) : SubDisc (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

theorem SuperDisc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SuperDisc x) :
    SuperDisc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem SuperDisc.conj {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SuperDisc x) : SuperDisc (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem HasContinuousRep.pair {x₁ : (ι → K) → Register B n α₁} {x₂ : (ι → K) → Register B n α₂}
    (h₁ : HasContinuousRep x₁) (h₂ : HasContinuousRep x₂) :
    HasContinuousRep (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

theorem Disc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : Disc x₁) (h₂ : Disc x₂) :
    Disc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

theorem SubDisc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : SubDisc x₁) (h₂ : SubDisc x₂) :
    SubDisc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

theorem SuperDisc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : SuperDisc x₁) (h₂ : SuperDisc x₂) :
    SuperDisc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem HasContinuousRep.deck {x : ∀ j, (ι → K) → Register B n (α j)}
    (h : ∀ j, HasContinuousRep (x j)) :
    HasContinuousRep (fun z => Register.deck (fun j => (x j) z)) :=
  (HasContinuousRep.packPi h).relabel (.addEquiv _)

theorem Disc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, Disc (x j)) :
    Disc (fun z => Register.deck (fun j => (x j) z)) :=
  (Disc.packPi h).relabel (.addEquiv _)

theorem SubDisc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, SubDisc (x j)) :
    SubDisc (fun z => Register.deck (fun j => (x j) z)) :=
  (SubDisc.packPi h).relabel (.addEquiv _)

theorem SuperDisc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, SuperDisc (x j)) :
    SuperDisc (fun z => Register.deck (fun j => (x j) z)) :=
  (SuperDisc.packPi h).relabel (.addEquiv _)

end

section
variable {J : Type} [Finite J]

theorem HasContinuousRep.lineup {x : J → (ι → K) → Register B n Unit}
    (h : ∀ j, HasContinuousRep (x j)) :
    HasContinuousRep (fun z => Register.lineup (fun j => (x j) z)) :=
  (HasContinuousRep.packPi h).relabel (.addEquiv _)

theorem Disc.lineup {x : J → (ι → ClosedUnitDisc) → Register B n Unit}
    (h : ∀ j, Disc (x j)) :
    Disc (fun z => Register.lineup (fun j => (x j) z)) :=
  (Disc.packPi h).relabel (.addEquiv _)

theorem SubDisc.lineup {x : J → (ι → ClosedUnitDisc) → Register B n Unit}
    (h : ∀ j, SubDisc (x j)) :
    SubDisc (fun z => Register.lineup (fun j => (x j) z)) :=
  (SubDisc.packPi h).relabel (.addEquiv _)

theorem SuperDisc.lineup {x : J → (ι → ClosedUnitDisc) → Register B n Unit}
    (h : ∀ j, SuperDisc (x j)) :
    SuperDisc (fun z => Register.lineup (fun j => (x j) z)) :=
  (SuperDisc.packPi h).relabel (.addEquiv _)

end

end Growth
end OAI.NumberTheory.Transcendence.Schanuel
