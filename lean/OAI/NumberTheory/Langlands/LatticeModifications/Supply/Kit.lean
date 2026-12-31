module

public import Mathlib.Data.Prod.Lex
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token

/-!
# Supply kits

A `Kit` at a point: available tokens, and an order (allowing ties)
on addresses. The order reflects scanning speed; within a speed
we treat low marks as faster than bundled steps, and high marks as
faster still. Thus comparing any two high marks via the bank just
before the earlier of them needs no other gaps.

A `Scale` is separate: it assigns the rank normalizations to markers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

structure Kit where
  tokens : Tokens
  key : Addr → ℚ
  deriving Inhabited

namespace Kit

def score (K : Kit) (t : Token) : ℚ ×ₗ ℕ :=
  toLex (K.key t.addr,
    match t.kind with
    | .mark _ true => 1
    | .mark _ false => 2
    | _ => 0)

def Before (K : Kit) (A B : Tokens) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, K.score a < K.score b

/-- `A` is **marked** at `m`, i.e., `A` already includes `m` and
only uses strictly slower tokens otherwise. -/
structure Marked (K : Kit) (A : Tokens) (m : Marker) : Prop where
  subset : m.word ⊆ A
  before : K.Before (A \ m.word) m.word

instance : LE Kit where
  le K L := K.tokens ⊆ L.tokens ∧ ∀ t ∈ K.tokens, K.key t.addr = L.key t.addr

instance : Preorder Kit where
  le_refl _ := ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  le_trans _ _ _ h h' :=
    ⟨h.1.trans h'.1, fun t ht => (h.2 t ht).trans (h'.2 t (h.1 ht))⟩

end Kit

structure Scale where
  factor : Token → ℝ
  pos : ∀ t, 0 < factor t

instance : Inhabited Scale := ⟨fun _ => 1, fun _ => zero_lt_one⟩

def Scale.unit (s : Scale) (m : Marker) : ℝ :=
  ∏ t ∈ m.word, s.factor t

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
