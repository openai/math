module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Signing

/-!
# Finite threshold sampling and approximation contract
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A : Alphabet} {P : F.Plan A} {δ : ℝ}

variable {U W : Screen S} {B : Alphabet}

/-- True signed contribution through a sight. -/
def aim (e : Sight U W) (f : Port A B) (H : U.Flag A) (Z : W.Flag B) : ℝ :=
  (e.left.flag (U.run f H)).pair (e.right.flag Z)

/-- Positive sample contribution. -/
def hit (e : Sight U W) (f : Port A B) (x : U.Cut A) (Z : W.Flag B) : ℝ :=
  (Score2.ind (e.left.cut (U.push f x))).pair (e.right.flag Z)

/-- A discretization valid uniformly across all ports, sights and tests. -/
def Represents {J : Type} (q : FinLaw J) (M δ : ℝ)
    (H : U.Flag A) (x : J → U.Cut A) : Prop :=
  ∀ {W} (e : Sight U W) {B} (f : Port A B) (Z : W.Flag B), Z.InRange 0 1 →
  ∀ {N}, 0 < N →
    |aim e f H (sign N Z) / (4*M*N) -
      (q.expect (fun j => hit e f (x j) Z) -
       q.expect (fun j => rk (e.left.cut (x j)))/2 -
       (e.right.flag Z).mean/2 + e.screen.rank/4)| ≤
    δ^4 * e.screen.rank

structure Sampler (P : F.Plan A) (δ : ℝ) where
  valid : P.Valid δ
  J : Type
  q : FinLaw J
  cut (i : P.ι) (a : P.Ω i) (j : J) : (F.slot (P.cell i a)).Cut A
  level (i a j) : ∃ t ∈ Set.Ioc (-P.M) P.M, cut i a j = (P.input i a).ge t
  cost (i : P.ι) (a : P.Ω i) (j : J) : ℝ
  bill (i a j) : (F.fee (P.cell i a)).bill (cut i a j) ≤ ↑(cost i a j)
  rent (i a) : q.expect (cost i a) ≤ P.rent i a
  represents (i a) : Represents q P.M δ (P.input i a) (cut i a)
  p : FinLaw (∀ i, P.Ω i × J)
  replaces : Replaces p
  coord (i) (r : P.Ω i → J → ℝ) :
    p.expect (fun w => r (w i).1 (w i).2) =
      (P.law i).expect (fun a => q.expect (r a))
  mem (w) (h : w ∈ p.support) (i) : (w i).1 ∈ (P.law i).support
  shift (g : ∀ i, Equiv.Perm (P.Ω i))
      (hg : ∀ i a, P.law i (g i a) = P.law i a) (r) :
    p.expect (fun w => r fun i => (g i (w i).1, (w i).2)) = p.expect r

def fraction (P : F.Plan A) (i : P.ι) : ℝ := P.m i / P.c

theorem piece_nonneg (h : P.Valid δ) (i) : 0 ≤ P.m i := by
  obtain ⟨a⟩ := (P.law i).nonempty
  rw [← h.mass i a]
  exact Shape.mass_nonneg _

namespace Sampler
variable (σ : Sampler P δ)

abbrev Ω (i : P.ι) := P.Ω i × σ.J
abbrev Sample := ∀ i, σ.Ω i

theorem lot : Lot σ.p (fraction P) δ where
  pos := σ.valid.pos
  lt := σ.valid.lt
  replaces := σ.replaces
  nonneg i := div_nonneg (piece_nonneg σ.valid i) σ.valid.mass_pos.le
  small i := (div_le_iff₀ σ.valid.mass_pos).mpr (σ.valid.small i)
  mass := by
    unfold fraction
    rw [← Finset.sum_div]
    exact div_self σ.valid.mass_pos.ne'

end Sampler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
