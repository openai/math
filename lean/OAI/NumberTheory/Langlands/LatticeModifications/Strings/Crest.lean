module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Furnace

/-!
# Further heat from a furnace

More estimates with the same uniform settings as for Steam.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Filter Supply Vacuum Kiln Dust Custodian Boiler
open Mirror (Gear)
open scoped Ac

structure Crest (M : Manometer) (T : Guides) (d : ℕ) (δ : Dial) : Prop
    extends Ignites M T d δ where
  bakes [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {g : I → Gear}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
      [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
      [∀ i, Subsingleton (Eval (C i))]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}
    {M' : Manometer} {H : Shelf} {vol : Volume} {rate : I → RateCard}
    {O : BoxOffice C r v} {m : ∀ i, Mill (g i).N Badge} :
    M' ≤ M → Furnace M' T d H vol rate O m →
    Oven U H δ rate g (fun i => (m i).b) vol

class CrestKit : Prop where
  ignite (M : Manometer) (T : Guides) (d : ℕ) :
    Tuned T → 0 < d → ∃ δ, Crest M T d δ

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
