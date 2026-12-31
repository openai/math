module
import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
import OAI.NumberTheory.Langlands.H0Move
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh

/-! # Change of currency along an exact functor -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {H J : Heart} {Y : Mint H} {Z : Mint J}

/-- Pass along `V`: a map of coin metals with isomorphisms on zeroth
cohomology and ascent, compatible on ascent-then-pay. -/
public structure Currency (y : Y.Tails) (z : Z.Tails) (V : AF H.C J.C) where
  post : Y.metal.C ⟶ Z.metal.C
  shows : post.Shows Y.metal.price Z.metal.price 1
  h : AI (Y.H0.seq V) ((acFunctor post.h).seq Z.H0)
  up : Y.up ⋙ post.h ≅ (Z.withView V).up
  settle (X : H.C) : (h.app (Y.rise X)).hom ≫ₐ
      Z.H0.map (acIso (up.app X)).hom ≫ₐ (z.settle.app (V X)).hom =
      V.map (y.settle.app X).hom

variable (y : Y.Tails) (z : Z.Tails) (V : AF H.C J.C)
variable (G : Y.metal.C ⟶ Z.metal.C)
variable (s : G.Shows Y.metal.price Z.metal.price 1)
include s
lemma taxes : Y.metal.price.TExact (-1/2) Z.metal.price.toCuts (-1/2) G.h :=
  ⟨G.rep.exact,fun _ b => ⟨s.high b.1,s.low b.2⟩⟩
omit s

include y z s in
lemma payAlong (i : Y.up ⋙ G.h ≅ (Z.withView V).up) :
    Nonempty (AI (Y.H0.seq V) ((acFunctor G.h).seq Z.H0)) := by
  let t := taxes G s
  -- On hearts.
  let lift : AI (Y.lift.seq t.heart) (V.seq Z.lift) :=
    ⟨fun X => .heart (i.app X), fun f => i.hom.naturality f⟩
  -- Go backwards via the unit.
  let j : AI (Y.pay.seq V) (t.heart.seq Z.pay) :=
    (z.bal.pre (Y.pay.seq V)).trans <|
    ((lift.symm.pre Y.pay).post Z.pay).trans (y.paidLift.symm.post (t.heart.seq Z.pay))
  exact ⟨(j.pre (Y.metal.price.coh _)).trans (t.coh.post Z.pay)⟩

include s in
lemma fromPay (h : AI (Y.H0.seq V) ((acFunctor G.h).seq Z.H0)) :
    Nonempty (Currency y z V) := by
  let t := taxes G s
  -- On hearts, H0 is fully faithful.
  let r := (Z.metal.price.heartIncl (-1/2)).seq Z.H0
  have e : r.IsEquiv := z.isEquiv.of_iso Mint.Tails.retract.symm
  let a : AI ((Y.lift.seq t.heart).seq r) ((V.seq Z.lift).seq r) :=
    (h.symm.pre Y.rise).trans ((y.settle.post V).trans (z.settle.symm.pre V))
  let b := e.full.preimageAI e.faithful a
  refine ⟨G,s,h,NatIso.ofComponents (fun X => (b.app X).unheart) (fun f => b.natural f),fun X => ?_⟩
  have g : r.map (b.app X).hom =
      (h.app (Y.rise X)).inv ≫ₐ V.map (y.settle.app X).hom ≫ₐ (z.settle.app (V X)).inv :=
    e.full.map_preimage (a.app X).hom
  change _ ≫ₐ r.map (b.app X).hom ≫ₐ _ = _
  erw [g,Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv_seq,IsoA.inv_hom,Mor.seq_aid]

/-- Change of currency out of the `Db` metal. -/
public theorem currency [Db.Law] (k : H.coin.Tails) {V : AF H.C J.C} (w : V.Scales 1) :
    Nonempty (Currency k z V) := by
  let := z.metal.integral.iMeasured
  have g := z.toGood.withView w
  obtain ⟨d,i⟩ := Db.realize g.exact
  have s : (DMap.mk d).Shows H.coin.metal.price Z.metal.price 1 :=
    Db.shows_realize z.metal.integral
      ⟨g.exact, fun x => (z.metal.integral.iMeasured_length _).trans (g.mass x), zero_le_one⟩ one_pos i
  exact fromPay k z V _ s (payAlong k z V _ s
    (Functor.isoWhiskerLeft _ (DMap.hMk d) ≪≫ eqToIso i)).some

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
