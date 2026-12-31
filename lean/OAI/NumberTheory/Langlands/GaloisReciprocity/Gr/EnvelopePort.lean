module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Reading slots under an ambient envelope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter

/-- A width at a time, a slot reading compatible with an envelope.
`Y` reference pressure; `F` slot pressure; `y` envelope levels. -/
structure PortAt {N L S : Type}
    [CompleteLattice N] [Ranked N] [Lattice L] [Ranked L]
    [CompleteLattice S] [Ranked S]
    (Y : Score N) (c m : ℝ) (X : L) (y : ℝ → L)
    (F : Score S) (r : S → L) : Prop where
  prob : rk (⊤ : S) = 1
  rank (x) : c * rk (r x) = m * rk x
  sup (x z) : r (x ⊔ z) = r x ⊔ r z
  top : r ⊤ = X
  le (t) : r (F.ge t) ≤ y t
  hist (t) : rk (F.ge t) = rk (Y.ge t)

namespace PortAt

variable {N L S : Type} [CompleteLattice N] [Ranked N] [Lattice L] [Ranked L]
    [CompleteLattice S] [Ranked S]
    {Y : Score N} {c m : ℝ} {X : L} {y : ℝ → L}
    {F : Score S} {r : S → L} (h : PortAt Y c m X y F r)
include h

theorem mono : Monotone r := fun _ _ hx =>
  sup_eq_right.mp (by rw [← h.sup, sup_eq_right.mpr hx])

theorem box (hc : 0 ≤ c) (t : ℝ) : rk (Y.ge t) * m ≤ c * rk (X ⊓ y t) := by
  rw [← h.hist, mul_comm, ← h.rank, ← h.top]
  exact mul_le_mul_of_nonneg_left (rk_mono (le_inf (h.mono le_top) (h.le t))) hc

variable [CutOK N] [CutOK S]

theorem ge_bot {t} (ht : Y.ge t = ⊥) : F.ge t = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [h.hist, ht, rk_bot, rk_bot])).symm

omit [CutOK N] [CutOK S] in
theorem ge_top (hp : rk (⊤ : N) = 1) {t} (ht : Y.ge t = ⊤) : F.ge t = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [h.hist, ht, hp, h.prob])

theorem fits (hp : rk (⊤ : N) = 1) {b : Bins} (hb : b.Fits Y) : b.Fits F :=
  ⟨h.ge_bot hb.1, h.ge_top hp hb.2⟩

theorem inRange (hp : rk (⊤ : N) = 1) {a b : ℝ} (hy : Y.InRange a b) : F.InRange a b := by
  constructor
  · intro t
    rw [Score.ge_constant]
    split
    · rename_i ht
      rw [h.ge_top hp (top_unique (by simpa [ht] using hy.1 t))]
    · exact bot_le
  · intro t
    rw [Score.ge_constant]
    split
    · exact le_top
    · rename_i ht
      rw [h.ge_bot (bot_unique (by simpa [ht] using hy.2 t))]

theorem bounded (hp : rk (⊤ : N) = 1) (hy : Y.Bounded) : F.Bounded :=
  let ⟨a,b,hb⟩ := hy
  ⟨a,b,h.inRange hp hb⟩

end PortAt

namespace Envelope

variable {I : Type} {A : I → Base} [∀ i, (A i).R.Coherent]
variable {V : ∀ i, View (A i)} {N : I → Type}
  [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)]

variable {S : I → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
variable (E : Envelope V) (U : UFrame I) (Y : ∀ i, Score (N i))

/-- Box slot port. -/
def DryPort (w : ℝ) (D : Box 0.54) (F : ∀ i, Score2 (S i))
    (r : ∀ i, S i → (V i).Cut w) : Prop :=
  ∀ᶠ i in U.f, PortAt (Y i) (V i).c D.mass ((V i).box w D) (E.y w i).ge (F i) (r i)

/-- Aperture port. -/
def WetPort (w : ℝ) (p : Nat.Primes) (a b : ℝ) (D : Box 0.54) (F : ∀ i, Score2 (S i))
    (r : ∀ i, S i → (V i).Win w p a b) : Prop :=
  ∀ᶠ i in U.f, PortAt (Y i) (V i).c (Arith.width a b * D.mass)
    ((V i).sp w p a b ((V i).box w D))
    (fun t => (V i).sp w p a b ((E.y w i).ge t)) (F i) (r i)

end Envelope

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
