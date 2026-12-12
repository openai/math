module

public import OAI.NumberTheory.Transcendence.Deep.Weil.FrobForm
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Local purity input to paper 1

The assembly node `LocalPurity` packages the good-reduction form of
the Weil conjectures needed in §§F,G. This is an intermediate result:
the Extension assumption will be **proved** at the place of use via
crystalline operations, so that the purity conclusion will apply to the
actual crystalline Frobenius action. By design we need only its action
after extension to ℂ and comparison with Betti.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil

open Cell Betti

variable {S : Setting}

abbrev stdC : (Sp ℂ).pt ℂ := Sp.pt (.id ℂ)

/-- Generic fiber at an embedding (or ring map) τ. -/
abbrev fiber (τ : S.O →+* ℂ) (X : SchFT S.O) : SchFT ℂ :=
  X.baseChange (Sp.map τ)

/-- Our interface cohomology. -/
abbrev HBC (τ : S.O →+* ℂ) (X : SchFT S.O) (i : ℤ) :=
  (single (fiber τ X)).HB stdC ℂ i

/-- Ordinary pullbacks in HBC. -/
abbrev pullC (τ : S.O →+* ℂ) {X Y : SchFT S.O} (f : X ⟶ Y) (i : ℤ) :
    HBC τ Y i →ₗ[ℂ] HBC τ X i :=
  pullB stdC ℂ i (singleMap (f.baseChange (Sp.map τ)))

/-- Cup product in the HB of a singleton, via the defining comparison. -/
def cupSingle {B : Scheme.{0}} {X : SFT B} {s : B.pt ℂ}
    {i j k : ℤ} (h : i+j=k) (x : (single X).HB s ℂ i) (y : (single X).HB s ℂ j) :
    (single X).HB s ℂ k :=
  (singleB s ℂ k X).symm (cupH h (singleB s ℂ i X x) (singleB s ℂ j X y))

/-- A contravariant extension of HBC on smooth projectives over S.O,
allowing special morphisms. -/
structure Extension (τ : S.O →+* ℂ) where
  sp {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) (i : ℤ) :
    HBC τ Y i →ₗ[ℂ] HBC τ X i
  sp_red {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : X ⟶ Y) (i : ℤ) :
    sp (red f) i = pullC τ f i
  sp_comp {X Y Z : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    [Smooth Z.π] [IsProjective Z.π]
    (f : special X ⟶ special Y) (g : special Y ⟶ special Z) (i : ℤ) :
    sp (f ≫ g) i = sp f i ∘ₗ sp g i
  sp_cup {X Y : SchFT S.O} [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : special X ⟶ special Y) {i j k : ℤ} (h : i+j=k)
    (x : HBC τ Y i) (y : HBC τ Y j) :
    sp f k (cupSingle h x y) = cupSingle h (sp f i x) (sp f j y)

/-- Rational characteristic polynomial and weight norm property. -/
def WeilRoots (q : ℕ) (i : ℤ) (χ : Polynomial ℂ) : Prop :=
  (∃ g : Polynomial ℚ, g.map (algebraMap ℚ ℂ) = χ) ∧
    (∀ a : ℂ, χ.IsRoot a → ‖a‖ ^ 2 = (q : ℝ) ^ i)

/-- Local purity for the action of any extension. We require only
injectivity in degree zero for that action of Frobenius. -/
class LocalPurity : Prop where
  roots {S : Setting} {τ : S.O →+* ℂ} (E : Extension τ)
    {X : SchFT S.O} [Smooth X.π] [IsProjective X.π]
    {f : special X ⟶ special X} {n : ℕ}
    (hn : 0 < n) (hf : FrobForm f n)
    (h0 : Function.Injective (E.sp f 0))
    (i : ℤ) [Module.Finite ℂ (HBC τ X i)] :
    WeilRoots (S.p ^ n) i (E.sp f i).charpoly

theorem LocalPurity.prime [LocalPurity] {τ : S.O →+* ℂ} (E : Extension τ)
    {X : SchFT S.O} [Smooth X.π] [IsProjective X.π]
    {Y : SchFT (ZMod S.p)} [Smooth Y.π] [IsProjective Y.π]
    {u : Sp S.k ⟶ Sp (ZMod S.p)} {c : SFT.Cart u (special X) Y}
    {f : special X ⟶ special X} (h : c.Comm c f Y.frob)
    (h0 : Function.Injective (E.sp f 0))
    (i : ℤ) [Module.Finite ℂ (HBC τ X i)] :
    WeilRoots S.p i (E.sp f i).charpoly := by
  simpa only [pow_one] using roots E (by decide : 0 < 1) (FrobForm.of_primeField h) h0 i

end OAI.NumberTheory.Transcendence.Deep.Weil
