module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker.Lit.StickerSwarm
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Penny

/-!
# Salad on a single marked word

Its meal portion coincides with the annually garnished cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Salad

open PIT Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  [Serre.Available.{0}] {vol : Qty → ℝ} (k : Salad s p vol)
include k

lemma garnish_word
    {x A} (E : Battery M) (ha : Swarm s x (.word A E))
    (plain : ∀ᶠ i in s.U.f, (A i).Plain)
    {P : Plate p} (t : Tight s x x P P) :
    morsel s.U p (garnish p A (fun i => P.cut i (A i)) E) =
      P.salad s.U x (.word A E) := by
  rw [← k.alt ha t (Receipts.valid_word E plain)]
  exact congrArg (morsel _ _) (funext fun i => (P.claim_word A E i).symm)

lemma garnish_sticker
    (c : Calories s p vol)
    {a : Stereo.Sticker I} (ha : a.Lit s)
    {P : Plate p} (t : Tight s a.fare a.fare P P)
    (E : Battery M) (hr : HasRoom s.U p (.word a.bag E)) :
    morsel s.U p (garnish p a.bag (fun i => P.cut i (a.bag i)) E) =
      P.salad s.U a.fare (.word a.bag E) :=
  k.garnish_word E (ha.swarm c E hr) ha.plain t

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Salad
