module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Shrinking horizontal ownership along word extensions

Input: a tier, i.e., a sequence of words with one marker (and batch
gate) at a limiting width. A larger tier consisting of word extensions
and **retaining this marker**.

We are at a single yaw (rational positive). Charge both widths.
Use one family of points (the flecks) for both tiers. Each word of
each tier gets a paid-for opal at the yaw:

* Each point coupon is there (WaxYears).
* Each coupon lies in the opal almost everywhere.
* The opal is well approximable by finite families of coupons.

The opals and coupons live on the actual wires. We ask if an opal is
*close*, in distance divided by unit, to some horizontal cut. Rasp law:
if the larger one is close, so is the smaller.

URI: horizontal cuts from an attained wire system (possibly varying
by year); testing via a wire-system embedding.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rasp
open Supply PIT KH Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}

variable (d : Deck U) (T : I → Terrain l y) (A : I → Tokens)

abbrev Cut := ∀ i, o.Cuts S (glyph d A i)

abbrev cost (B : Backdrop) (i : I) :=
  (T i).unit B.gears (glyph d A i)

def Within {H : I → WireSys B.N} (ρ : ∀ i, (H i).Emb o.sys)
    (x : Cut (o := o) (S := S) d A) (ε : ℝ) : Prop :=
  ∀ᶠ i in U.f, ∃ w : B.Cuts S (H i) (glyph d A i),
    rdist (ρ i w) (x i) / cost d T A B i < ε

variable {d T A} {j : ℕ} {M : Type}

structure Collected (d : Deck U) (T : I → Terrain l y) (A : I → Tokens)
    (φ : M → Fleck (fun i => (T i).venue) j)
    (b : ℚ) (x : Cut (S := S) (o := o) d A) : Prop where
  coupons : ∃ k : M → Cut (S := S) (o := o) d A,
    (∀ m, WaxYears d T (φ m) b (k m)) ∧
    (∀ m, ∀ᶠ i in U.f, k m i ≤ x i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ E : Finset M, ∀ᶠ i in U.f,
      gap (x i) (E.sup fun m => k m i) ≤ ε * cost d T A B i

variable [Serre.Available.{0}]

def Law (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {y : ℕ → S.QuakeShape}
    {T : I → Terrain l y} {g : Face} {j}
    {M : Type} {φ : M → Fleck (fun i => (T i).venue) j} {a b : ℚ},
    d.Valid → Terrain.Fitting U g T → g.slots = {j} →
    (∀ m, Morning D U T g (φ m) a) → 0 < b →
    ∀ {n batch x x' A W},
      Tier d g batch x A n → Tier d g batch x' W n →
      XP.Live g a x b → XP.Live g a x' b →
      (∀ᶠ i in U.f, A i ⊆ W i) →
      ∀ {u v}, Collected d T A φ b u → Collected d T W φ b v →
      ∀ {H : I → WireSys B.N} [∀ i, (H i).Attained] {ρ : ∀ i, (H i).Emb o.sys},
      ∀ {ε δ}, 3 * ε < δ → Within d T W ρ v ε → Within d T A ρ u δ

end OAI.NumberTheory.Langlands.LatticeModifications.Rasp
