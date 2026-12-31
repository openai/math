module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.ProvinceResults
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Palettes

/-!
# Getting trust

A morning wallet satisfies the structural parts of Trusted; it
suffices to provide solvency, the fiscal rule and warmth.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Spark.Morning

open CategoryTheory.Langlands

open Filter Mirror Custodian

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : Books g} {k : ∀ i, Spark S (D i) (z i) (g i) (b i)}
  {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {H : Fleet R p} {f : Supply.Face} {mask : Badges}
  (m : Morning k U H f T t mask)
  {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
  {A B E : Badges}

include m

local notation "purse" => wallet k U T (H.ore S) L

lemma wallet_blend
    (x : Listed mask Z A) (pB : Listed mask Z B) (pE : Listed mask Z E)
    (w : CatWords A B E) :
    (purse A).Blend (purse B) (purse E) (b.mul A B E)
      (fun i => (k i).amb.mul A B E) :=
  Spark.wallet_blend _ _ (m.mono pE.sub).good w (x.slots.trans pE.slots.symm)
    (pB.slots.trans pE.slots.symm)

lemma par (x : Listed mask Z E) (w : CatWords A B E) (lag : Terrain.Behind U z B A) :
    Par (purse A).money (purse E).money := by
  refine (wallet_bounty _ m.good (w.left.trans x.sub)).trans ?_
  exact EventuallyEq.trans (lag.bounty w (m.mono x.sub).valid ..)
    (wallet_bounty _ m.good x.sub).symm

variable {L} {s : Shelves g} {d : ℝ → ℝ}

lemma trust
    (sol : Solvent k U T t (H.ore S) mask)
    (hl : L.Honest)
    (stock : ∀ᶠ i in U.f, Equipped (s i))
    (inc : ∀ A, Listed mask Z A → (purse A).crate.Fiscal L.O (L.width t A))
    (dim : Dimmer d)
    (warm : ∀ A B E, Listed mask Z A → Listed mask Z B → Listed mask Z E →
      CatWords A B E → Terrain.Behind U z B A →
      (purse A).Warm L.O (purse B) (purse E) s d (L.width t A) (L.width t B) (b.mul A B E)) :
    (purse).Trusted L.O s d (L.width t) (Listed mask Z) (Terrain.Behind U z) where
  weather := ⟨hl.sound, hl.no_credit, stock.mono fun _ h => h.toStock⟩
  dimmer := dim
  promising x := by
    have a := sol.fiscal L hl x
    have b := inc _ x
    exact {
      wide := b.wide
      fiscal := a
      pay := b.pay
      leak := fun ra rb _ _ _ => b.leak ra rb
      printable := a.printable
        (stock.mono fun _ h _ => h.sal _)
        (stock.mono fun _ h _ => h.sal _)
    }
  add _ _ _ w := L.width_cat t w
  blend x y z w := ⟨_,m.wallet_blend L x y z w⟩
  par _ _ z := m.par L z
  warm := warm _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Spark.Morning
