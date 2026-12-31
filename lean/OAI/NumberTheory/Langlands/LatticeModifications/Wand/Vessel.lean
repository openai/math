module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Length estimate for a pair of pose arrays

Here we state the estimate: a lower bound (up to error)
for the length gained over array false by adding array true.
Length here is of a join of reduced cuts (at fixed window width).

The bound uses one pair of workers for which we assume `Rates.Pays`
at certain prices, and measures how much the *true* array can contribute
on the remaining leaves, after paying.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open CategoryTheory.Langlands

open scoped Ac
open Rates

namespace Bowl

abbrev retain (b : Badge) (k : ℕ) : Reserve := fun b' n => !(b == b' && k == n)

abbrev pair (k : ℕ) : TrimBits := ⟨false, fun n => n == k⟩

end Bowl

open Bowl

/-- Gain delivered by one pair of workers. -/
def Vessel : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : Bool → S.Scope p} {y : Bool → ℕ → S.QuakeShape}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
    (D : Vocalist R p C)
    (x : Badge → Chip) (r : MicroLens)
    (A : Badges) (b : Badge) (hb : b ∈ A) (k : ℕ)
    {v : ∀ j, Venue (l j) (y j)} (s : Bool → Schedule S.clock)
    (L : Bool → ℕ) (X : ∀ j, Fin (L j) → (v j).Pose A.slots)
    {u : ℝ}, 0 < u →
    ∀ {M err : ℝ},
    let hb' : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    let m := r.micro b
    let offer := fun P (j : Bool) (i : Fin (L j)) =>
      D.vox.panelCut x r.layer P (s j) (X j i) (A.withZoom r.zoom)
    Pays u
        (fun z : (Σ j, Fin (L j)) => genRed u (D.vox.chip (x b) (pair k)
          ((X z.1 z.2).songs (s z.1) b hb' m) ((s z.1).score b)))
        M (fun z => if z.1 then 0 else u) (fun z => if z.1 then u / 2 else u) err →
    M * rk (Finset.univ.sup fun i => spend (u / 2) (genRed u (offer (retain b k) true i))) ≤
      gap (Finset.univ.sup fun i => genRed u (offer ⊤ true i))
          (Finset.univ.sup fun i => genRed u (offer ⊤ false i)) +
      err * ((∑ i, rk (offer (retain b k) true i)) + ∑ i, rk (offer (retain b k) false i))

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
