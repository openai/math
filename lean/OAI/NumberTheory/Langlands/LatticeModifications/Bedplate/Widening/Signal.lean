module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Carry
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Comparing a pair of signal-carried arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open _root_.CategoryTheory DG Widen Emission

variable {ι : Type} {L : Lab ι} {G H : Graph} {S T : Bedplate L G} {S' T' : Bedplate L H}
    {r s : ℝ} {θ : S.C ⟶ T.C} {θ' : S'.C ⟶ T'.C}

lemma Widening.signal (h : S.Widening T r θ) (k : S'.Widening T' r θ')
    {a b : Signal G H} (m : b.Meld a)
    {f : S.C ⟶ S'.C} {g : T.C ⟶ T'.C}
    (hf : ∀ ⦃z⦄, z ∈ L.tube → f.Shows (S.price z) (S'.price z) s)
    (hg : ∀ ⦃z⦄, z ∈ L.tube → g.Shows (T.price z) (T'.price z) s)
    (i : a.Carry (S.gen.post f.h) S'.gen)
    (j : b.Carry (T.gen.post g.h) T'.gen) :
    Nonempty (S.gen.post (θ ≫ g).h ≅ S.gen.post (f ≫ θ').h) :=
  h.square hg
    (fun _ hz => mul_comm s r ▸ (hf hz).trans (k.shows hz))
    (m.banded j ((i.post θ'.h).left (S.gen.postIso (DMap.hComp _ _))) k.banded)

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
