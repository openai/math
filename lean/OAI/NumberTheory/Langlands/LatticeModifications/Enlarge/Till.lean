module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.H0Move
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh

/-!
Change of realization from the coin. Following the proof in `../Pair/Illum/Currency`, after
getting the cohomology comparison we *rechoose* the isomorphism
on the heart for compatibility. Here's that proof with arbitrary
target metal (needn't realize all of its heart by the given
coefficients).
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {H : Heart} {Y Z : Mint H}

private lemma changeOfShows (y : Y.Tails) (G : Y.metal.C ⟶ Z.metal.C)
    (s : G.Shows Y.metal.price Z.metal.price 1)
    (i : Y.up ⋙ G.h ≅ Z.up) : Nonempty (Change y Z) := by
  have t : Y.metal.price.TExact (-1 / 2) Z.metal.price.toCuts (-1 / 2) G.h :=
    ⟨G.rep.exact, fun _ b => ⟨s.high b.1, s.low b.2⟩⟩
  let lift : AI (Y.lift.seq t.heart) Z.lift :=
    ⟨fun X => .heart (i.app X), fun f => i.hom.naturality f⟩
  let j : AI (Y.pay.seq Z.lift) t.heart :=
    (lift.symm.pre Y.pay).trans (y.paidLift.symm.post t.heart)
  let h : AI (Y.H0.seq Z.lift)
      ((acFunctor G.h).seq (Z.metal.price.coh (-1 / 2))) :=
    (j.pre (Y.metal.price.coh _)).trans t.coh
  -- Any such H0 comparison will do; rechoose the iso on hearts to match.
  clear_value h
  let r := (Z.metal.price.heartIncl (-1 / 2)).seq (Z.metal.price.coh (-1 / 2))
  let η := Z.metal.price.heartCoh (-1 / 2)
  have e : r.IsEquiv := (AF.IsEquiv.id _).of_iso η
  let a : AI ((Y.lift.seq t.heart).seq r) (Z.lift.seq r) :=
    (h.symm.pre Y.rise).trans ((y.settle.post Z.lift).trans (η.pre Z.lift))
  let b := e.full.preimageAI e.faithful a
  refine ⟨G, s, NatIso.ofComponents (fun X => (b.app X).unheart)
    (fun f => b.natural f), h, fun X => ?_⟩
  have g : r.map (b.app X).hom =
      (h.app (Y.rise X)).inv ≫ₐ Z.lift.map (y.settle.app X).hom ≫ₐ (η.app (Z.lift X)).hom :=
    e.full.map_preimage (a.app X).hom
  change _ ≫ₐ r.map (b.app X).hom ≫ₐ _ = _
  erw [g, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv_seq, IsoA.hom_inv, Mor.seq_aid]

/-- A change from coin to any good rate-one mint.
-/
public theorem changeCoin [Db.Law] {H : Heart} (y : H.coin.Tails) {Z : Mint H} (z : Z.Good 1) :
    Nonempty (Change y Z) := by
  let := z.metal.integral.iMeasured
  obtain ⟨d, i⟩ := Db.realize z.exact
  have s : (DMap.mk d).Shows H.coin.metal.price Z.metal.price 1 :=
    Db.shows_realize z.metal.integral
      ⟨z.exact, fun X => (z.metal.integral.iMeasured_length _).trans (z.mass X), zero_le_one⟩
      one_pos i
  exact changeOfShows y _ s
    (Functor.isoWhiskerLeft _ (DMap.hMk d) ≪≫ eqToIso i)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
