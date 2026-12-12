module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower

/-!
# The tensor-price multiplicity obstruction

For arithmetic applications we want high-multiplicity vanishing with
controlled coefficient height. We obtain this at any fixed layout and
format, in all sufficiently high degrees.

The coefficients are indexed by words; they describe a homogeneous
polynomial, obtained by pairing against a tensor power. `PairVanishes`
asserts vanishing to order strictly greater than `θ*n` at an atom of
discount `g`, along a direction of price within `d` of the benchmark.
Even when the overhead `h` for pricing arbitrary tensors is very large,
the multiplicity ratio can be taken independent of `h`. It is the
*coefficient height bound* which grows with `h`.

This is a dual form of the meshes/truncations used in the arithmetic
transfer arguments in the target papers. The multiplicity obstruction
serves all six papers, in conjunction with product-formula iteration
for sensor certificates or the direct transfer criterion of
`TransferSpec` here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I X : Type}

/-- Algebraic-integer atom. `Cheap` will be a price bound, tested in all conjugates. -/
structure Atom (Cheap : (I → ℂ) → ℝ → Prop) (B p : ℝ) (T : I → qbar) : Prop where
  integral (i : I) : IsIntegral ℤ (T i)
  house (σ : qbar →+* ℂ) (i : I) : ‖σ (T i)‖ ≤ (2 : ℝ) ^ B
  cheap (σ : qbar →+* ℂ) : Cheap (σ ∘ T) p

/-- A lift from a raw format to a tensor format. Allows auxiliary
resources (such as catalysts); the lift reads a single entry at a time. -/
structure EntryLift (I X : Type) where
  row : X → I
  sign : X → ℤ
  bound (x : X) : |sign x| ≤ 1

def EntryLift.act (E : EntryLift I X) (T : I → ℂ) : X → ℂ :=
  fun x => E.sign x * T (E.row x)

/-- Arithmetic price obstruction, assembly node. Estimates use bits. -/
class Multiplicity : Prop where
  /-- Existence of a small integral separator for cheap atoms. Price is measured
  after the lift, if any. See also `exists_sep` for identity lift. -/
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : EntryLift I X} {Y : I → ℤ} {w : ℝ}
      (hY : IsTarget L (E.act fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, TP L (E.act T) (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (fun T => TP L (E.act T)) B (w-g) a →
        Atom (fun T => TP L (E.act T)) B (w+d) b → PairVanishes f θ a b

theorem Multiplicity.exists_sep [Multiplicity] [Finite X] {L : Layout Plane X}
    {Y : X → ℤ} {w : ℝ}
    (hY : IsTarget L (fun x => Y x) w)
    (hwidth : Width L.supp 100)
    {B h g d θ : ℝ} (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
    (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
    (hexpensive : ∀ T, TP L T (w + h))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → X) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : X → qbar, Atom (TP L) B (w-g) a →
        Atom (TP L) B (w+d) b → PairVanishes f θ a b := by
  let E : EntryLift X X := ⟨id, fun _ => 1, by simp⟩
  have act (T) : E.act T = T := by funext; simp [E, EntryLift.act]
  simpa only [act] using
    Multiplicity.lift (E := E) (Y := Y) (w := w) (by rwa [act]) hwidth hB hX hX
      hg hgd hd hdh (fun _ => hexpensive _) hθ hθ' hrate

end OAI.NumberTheory.Transcendence.Tensor.Dual
