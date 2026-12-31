module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Immersion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch

/-!
# Deletion property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites CategoryTheory Shape

/-- Complete set of primes. -/
def Cof.all : Cof := ⟨Set.univ, by simp⟩

abbrev whole : Timed := ⟨.right Cof.all⟩

abbrev forgetPrimes (S : Cof) : (⟨.right S⟩ : Timed) ⟶ whole :=
  ⟨⟨Set.subset_univ _⟩,1⟩

abbrev timeArrow (i : Timed) (t : Time) : i ⟶ i := ⟨𝟙 _,t⟩

variable {k : Type} [CommRing k] (P : Pseudo k Timed)

def Stays (U : (P.obj whole).Patch) : Prop :=
  ∀ t, U.restrict (P.map (timeArrow whole t)) = U

/-- Minimal nonempty invariant closed locus, encoded by its open
complement (as are all closed loci). -/
def Minimal (U : (P.obj whole).Patch) : Prop :=
  U ≠ ⊤ ∧ Stays P U ∧ ∀ V, V ≠ ⊤ → Stays P V → U ≤ V → V ≤ U

abbrev Indexed (U : Nat.Primes → (P.obj whole).Patch) : Prop :=
    Function.Injective U ∧
    (∀ V, Minimal P V ↔ ∃ p, V = U p) ∧
    (∀ p, ∃ V, U p ≤ V ∧ IsCoatom V) ∧
    (∀ p V, U p ≤ V → IsCoatom V → ∀ t,
      V.restrict (P.map (timeArrow whole t)) = V ↔
        t.toAdd ∈ AddSubgroup.zmultiples (Real.log p.val)) ∧
    ∀ S, Record.Chart.Onto (P.map (forgetPrimes S)) (fun y => ∀ p ∉ S.val, (U p).on y = ⊤)

/-- Statement `fc:standard:deletion`, for the right leg of a span diagram.

For cofinite S the display map for deletion is an equivalence onto the
open complement of the deleted-primes loci:
fully faithful with image there, and every object (test) of the target off all those
loci (i.e. in this open substack) lifts, up to an iso. -/
def Deletion : Prop := ∃ U, Indexed P U

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
