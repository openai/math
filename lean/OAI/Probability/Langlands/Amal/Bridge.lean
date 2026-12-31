module

public import OAI.NumberTheory.Langlands.TensorInsert
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.MorMetric

/-!
# Bridge to the cocycle obstruction
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

namespace Bridge

abbrev edge : Ctx Bool := (Ctx.leaf false).pair (.leaf true)

variable {A B : Ac.{0}} [Tensor A] [Tensor B]

abbrev obj (R C : A) : Bool → A
 | false => R
 | true => C

def place {R C : A} (p : Mor (R ⊗ₒ C) (R ⊗ₒ C)) {w : Ctx Bool} (e : edge.Emb w) :
    Mor (w.eval (obj R C)) (w.eval (obj R C)) :=
  (Active.id A).insert e (obj R C) p

def coords {w : Ctx Bool} (i : w.pos → ℕ) (e : edge.Emb w) : ℕ × ℕ :=
  (i (e (.inl ())), i (e (.inr ())))

def atSplit {R C D E : A} (p : Mor (R ⊗ₒ C) (R ⊗ₒ C)) (e : IsoA D (C ⊗ₒ E)) :
    Mor (R ⊗ₒ D) (R ⊗ₒ D) :=
  (R ◁ₐ e.hom) ≫ₐ (tAssoc R C E).inv ≫ₐ (p ▷ₐ E) ≫ₐ (tAssoc R C E).hom ≫ₐ (R ◁ₐ e.inv)

end Bridge

open Bridge

variable {A B : Ac.{0}} [Tensor A] [Tensor B] [Abel A] [Abel B] [Measured A] [Measured B]

/-- A grid of bits represented both on the original blocks and with a row pinned.
`prob l` = probability the bits at all cells listed in `l` are true.
False-positions of wiring contexts are row factors, true-positions are columns.
`rel D` allows comparing pinned projectors with *any* other data on shared
A-coefficients. -/
structure Bridge (j : TFun A B) (prob : List (ℕ × ℕ) → ℝ) where
  row : A
  col : A
  pin : B
  row_len : len A row = 1
  col_len : len A col = 1
  pin_len : len B pin = 1
  p : Mor (row ⊗ₒ col) (row ⊗ₒ col)
  idempotent : p ≫ₐ p = p
  commute {w : Ctx Bool} (e f : edge.Emb w) :
    place p e ≫ₐ place p f = place p f ≫ₐ place p e
  law {w : Ctx Bool} (i : w.pos → ℕ) (hi : Function.Injective fun k => (w.lab k, i k))
     (es : List (edge.Emb w)) :
    (len A).rk (es.map (place p)).prod = prob (es.map (coords i))
  q : Mor (pin ⊗ₒ j col) (pin ⊗ₒ j col)
  independent {w : Ctx Bool} (e f : edge.Emb w) (h : e (.inr ()) = f (.inr ())) :
    place q e = place q f
  rel (D : A) : Mor (row ⊗ₒ D) (row ⊗ₒ D) → Mor (pin ⊗ₒ j D) (pin ⊗ₒ j D) → Prop
  rel_sub {D x y x' y'} : rel D x x' → rel D y y' → rel D (x - y) (x' - y')
  rel_seq {D x y x' y'} : rel D x x' → rel D y y' → rel D (x ≫ₐ y) (x' ≫ₐ y')
  rel_rk {D x x'} : rel D x x' → (len A).rk x = (len B).rk x'
  rel_closed (D) : IsClosed {z | rel D (Prod.fst z) (Prod.snd z)}
  rel_ext {D} (f : Mor D D) : rel D (row ◁ₐ f) (pin ◁ₐ j.map f)
  rel_proj {D E : A} (e : IsoA D (col ⊗ₒ E)) :
    rel D (atSplit p e) (atSplit q ((j.iso e).trans (j.mul col E).symm))

end OAI.Probability.Langlands.Amal
