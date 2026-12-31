module

/-!
# Data tables

An elementary interface for large finite checks. Higher layers verify statements
about concrete tables using kernel reduction on packed bit vectors.
-/

@[expose] public section
namespace OAI.Tactic.SIMD

/-- A finite table of rows, indexed `0` through `size - 1`. To simplify indexing
and vectorization, the lookup function is total; for concrete input tables we take
the out-of-bounds rows to be all-zero bitpatterns. -/
structure Table (α : Type) where
  size : Nat
  row : Nat → α

variable {α β : Type}

instance : Membership α (Table α) :=
  ⟨fun t a => ∃ i < t.size, t.row i = a⟩

theorem Table.mem {t : Table α} {a : α} :
    a ∈ t ↔ ∃ i < t.size, t.row i = a := Iff.rfl

theorem Table.row_mem (t : Table α) {i : Nat} (hi : i < t.size) :
    t.row i ∈ t := ⟨i, hi, rfl⟩

/-- Codec for fixed-width rows. All bitpatterns valid, so indexing and other
operations can be total without validity checks or default-value normalization. -/
class Codec (α : Type) where
  width : Nat
  encode : α → BitVec width
  decode : BitVec width → α
  encode_decode (x) : encode (decode x) = x
  decode_encode (x) : decode (encode x) = x

namespace Codec

attribute [simp] encode_decode decode_encode

theorem encode_injective [Codec α] : Function.Injective (encode (α := α)) := by
  intro x y h
  simpa using congrArg decode h

theorem decode_injective [Codec α] : Function.Injective (decode (α := α)) := by
  intro x y h
  simpa using congrArg encode h

instance (w) : Codec (BitVec w) where
  width := w
  encode := id
  decode := id
  encode_decode _ := rfl
  decode_encode _ := rfl

instance : Codec Bool where
  width := 1
  encode := BitVec.ofBool
  decode x := x[0]
  encode_decode x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    simp
  decode_encode x := by cases x <;> rfl

instance : Codec Unit where
  width := 0
  encode _ := 0
  decode _ := ()
  encode_decode _ := BitVec.eq_of_getElem_eq (by omega)
  decode_encode _ := rfl

/-- Tuple layout: first field in low bits. -/
instance [Codec α] [Codec β] : Codec (α × β) where
  width := width β + width α
  encode x := encode x.2 ++ encode x.1
  decode x :=
    (decode (x.extractLsb' 0 (width α)), decode (x.extractLsb' (width α) (width β)))
  encode_decode x := by
    rw [encode_decode, encode_decode, BitVec.extractLsb'_append_extractLsb']
  decode_encode x := by
    rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right,
      decode_encode, decode_encode]

/-- Transport a codec along an equivalence. Used to derive codecs for records. -/
@[implicit_reducible] def via [Codec β] (f : α → β) (g : β → α)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : Codec α where
  width := width β
  encode x := encode (f x)
  decode x := g (decode x)
  encode_decode x := by rw [fg, encode_decode]
  decode_encode x := by rw [decode_encode, gf]

end Codec
end OAI.Tactic.SIMD
