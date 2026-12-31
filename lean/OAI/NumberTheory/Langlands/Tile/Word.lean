module

public import OAI.NumberTheory.Langlands.Tile.Defs
public import OAI.ArithmeticGeometry.Langlands.Word.More
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# Number field tiles

`Tile.word` takes a prefix of a word. `Tile.pair` links two word alphabets,
e.g. across places. In either case the tile section uses `Codec.τ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

open ArithmeticGeometry.Langlands

variable {E : Type} [Field E] [NumberField E]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (c : Codec E K) {t b : ℕ}

/-- Tile within one word. -/
def word (ht : t ≤ b) : Tile (Word K b) (Word K t) (Word K (b - t)) where
  top := (Word.reduce ht).toRingHom
  tail := (Word.reduce (Nat.sub_le b t)).toRingHom
  inj := (Word.incl (Nat.sub_le b t)).toAddMonoidHom
  sec := c.shift b
  top_sec := c.reduce_shift ht
  sec_zero := c.shift_zero
  injective := Word.incl_injective (Nat.sub_le b t)
  top_eq_zero_iff := Word.exact_incl_reduce (Nat.sub_le b t) ht (Nat.sub_add_cancel ht)
  inj_tail_mul x y := (Word.mul_incl (Nat.sub_le b t) x y).symm

@[simp]
theorem word_top (ht : t ≤ b) (x : Word K b) : (word c ht).top x = Word.reduce ht x :=
  rfl

@[simp]
theorem word_tail (ht : t ≤ b) (x : Word K b) :
    (word c ht).tail x = Word.reduce (Nat.sub_le b t) x := rfl

@[simp]
theorem word_sec (ht : t ≤ b) (x : Word K t) : (word c ht).sec x = c.shift b x := rfl

theorem incl_suf_word (ht : t ≤ b) (x : Word K b) :
    Word.incl (Nat.sub_le b t) ((word c ht).suf x) = c.high ht x :=
  (word c ht).inj_suf x

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  (d : Codec E L)

/-- Tile linking two words (possibly different residual characteristics). -/
def pair (t s : ℕ) : Tile (Word K t × Word L s) (Word K t) (Word L s) where
  top := RingHom.fst ..
  tail := RingHom.snd ..
  inj := AddMonoidHom.inr ..
  sec x := (x, c.move d s x)
  top_sec _ := rfl
  sec_zero := Prod.ext rfl (c.move_zero d)
  injective _ _ h := congr_arg Prod.snd h
  top_eq_zero_iff x := by
    change x.1 = 0 ↔ ∃ y, (0, y) = x
    simp [Prod.ext_iff, eq_comm]
  inj_tail_mul _ _ := Prod.ext (mul_zero _).symm rfl

/-- Reversed-pair tile, on the same product as `pair`. -/
def pairRev (t s : ℕ) : Tile (Word K t × Word L s) (Word L s) (Word K t) where
  top := RingHom.snd ..
  tail := RingHom.fst ..
  inj := AddMonoidHom.inl ..
  sec x := (d.move c t x, x)
  top_sec _ := rfl
  sec_zero := Prod.ext (d.move_zero c) rfl
  injective _ _ h := congr_arg Prod.fst h
  top_eq_zero_iff x := by
    change x.2 = 0 ↔ ∃ y, (y, 0) = x
    simp [Prod.ext_iff, eq_comm]
  inj_tail_mul _ _ := Prod.ext rfl (mul_zero _).symm

end OAI.NumberTheory.Langlands.Tile
