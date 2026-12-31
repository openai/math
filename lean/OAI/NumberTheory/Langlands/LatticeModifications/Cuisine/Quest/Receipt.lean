module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Drive

/-!
# Coupon interpolation API

For transferring tickets to irrational velocity vectors.

* Coupon: the non-depth part transfers directly from Rich on nearby rational
  drives, using exact geometry of the fixed prism lattice.
* Monotonicity allows passage on the `L` side.
* The depth statement edges over to a *faster* target, not by taking limits of
  entry but by applying the depth lemma to a compared shallower fee (valid
  already at Rich sites).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply LongBridge Mandate Filter
open scoped _root_.Topology

variable [Serre.Available.{0}]

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}

/-- The ticket data other than depth-to-entry; lives at arbitrary real velocity. -/
structure Coupon (r : Cab M P) (Ω : Worth.Mask S) (j : ℚ) (x : Qty) (a : Batch M.N)
    (k : ℝ) : Prop where
  live : (chest r Ω x a).Live
  view : ∃ b : Pane.Law, b.ok j ∧
    (chest r Ω x a).prism.film.View (Worth.mass Ω) b ∧
    b.B j = k / r.W * rate P j x
  top : (vault r).cut r.U a false = ⊤

/-- The driven prism L with a fixed target lattice. -/
abbrev driveShot (r : Cab M P) (Ω : Worth.Mask S) (x : Qty) (a : Batch M.N)
    (w : S.clock.Panel → ℝ) (m : Worth.Mask S) (i t : ℝ) :=
  let v := Clerk.pick r.wheel r.lamp x a
  let C := Clerk.filmCut (s := P.s) r.wheel (dial r) r.screen v.a
  C (0 + Worth.link (P.drive w).s (Ω ⊓ m) i t)

end

class ReceiptAPI : Prop where
  coupon
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r}
    {Ω : Worth.Mask S} {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ} :
    P.Good → (∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational → Rich (r.drive w) c) →
      0 < Worth.mass Ω Ω → Admitted r j x a k → Coupon r Ω j x a k
  mono
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r}
    {Ω : Worth.Mask S} {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ} :
    Rich r c → 0 < Worth.mass Ω Ω → Admitted r j x a k →
      ∀ {w₁ w₂}, w₁ ≤ w₂ → ∀ m t, 0 ≤ t →
      driveShot r Ω x a w₁ m j t ≤ driveShot r Ω x a w₂ m j t
  deep
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r}
    {Ω : Worth.Mask S} {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ} :
    Rich r c → 0 < Worth.mass Ω Ω → Admitted r j x a k →
      ∀ {w}, P.s.w ≤ w → ∀ {m}, m ≤ Ω → ∀ {t}, 0 ≤ t →
      ∀ R : Receipts M a, Receipts.Valid r.U R →
      ∃ T ≥ 0, let z := chest r Ω x a
               z.cabin.icon.push ((dial r).get (z.prism.L m j T)) ≤
               (wheel r.U r.lamp).fuse.cut ((r.screen (Worth.link (P.drive w).s m j t)).claim R)
  league
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I} {P : Site l y}
    {r : Cab M P} {c : CurtainFor r} :
    Rich r c → ∀ j, League r c j

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
