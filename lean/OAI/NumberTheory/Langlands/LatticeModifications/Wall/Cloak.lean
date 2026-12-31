module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Adornment

/-!
# A drape with complementary stamp
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ}

structure Cloak (M : Model (Layer.plain W l) T) (n : ℕ+) extends Drape M where
  b : EStamp M.gd
  mul : ∀ ⦃A⦄ (x : M.space A),
    e.ideal.val x * b.ideal.val x = Ideal.span {M.param.val x ^ (n : ℕ)}
  b_range : Set.range (ptMap s) = (b.pull M.gdSp).supp
  b_strict : Dense (((b.pull M.gdSp).pull q_equivariant.map).suppᶜ)

variable {M : Model (Layer.plain W l) T} {n : ℕ+}

def Cloak.swap (C : Cloak M n) : Cloak M n where
  e := C.b
  b := C.e
  S := C.Q
  Q := C.S
  adornS := C.adornQ
  adornQ := C.adornS
  s := C.q
  q := C.s
  s_equivariant := C.q_equivariant
  q_equivariant := C.s_equivariant
  s_base := C.q_base
  q_base := C.s_base
  s_closed := C.q_closed
  q_closed := C.s_closed
  cover := (Set.union_comm ..).trans C.cover
  range := C.b_range
  strict := C.b_strict
  vertical := by
    intro A x hx
    apply top_unique
    rw [← Ideal.span_singleton_eq_top.mpr (hx.pow (n:ℕ)), ← C.mul]
    exact Ideal.mul_le_right
  mul _ x := (mul_comm ..).trans (C.mul x)
  b_range := C.range
  b_strict := C.strict

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
