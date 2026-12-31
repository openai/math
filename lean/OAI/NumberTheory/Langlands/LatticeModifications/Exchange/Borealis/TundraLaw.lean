module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty

/-! # Unary coupons and pricing -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open Pair Illum Oriel
open DG Lab Emission Supply PIT XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}

structure Tundra (t : Narrow (f.years I)) (e : Spool f U)
    (F : Face) (a : ℚ) (m : f.records I) (c : Seal.Mode) : Prop where
  bare {wide v} (x : Bare e F m c wide)
    (h : Cuisine.Calories (m.station U F) ((f.years I).lamp m) v) (i : x.Eye) :
    len _ (x.hall.wire i) = v i.w
  paid {pose v d fare} (u : Paid e F m c t a pose)
    (h : Cuisine.Calories (m.station U F) ((f.years I).lamp m) v)
    (j : Brilliance t U F a m d fare) (k : u.Eye) :
    len _ (u.hall.wire k) = v k.w - fare k.w k.fee
  slip {wide} (x : Bare e F m c wide) {pose pose' t' a'}
    (u : Paid e F m c t a pose) (u' : Paid e F m c t' a' pose') {i k k'}
    (σ : Slip x u i k) (σ' : Slip x u' i k')
    (h : Quoin t t' U F m i.w k.fee k'.fee) :
    σ.incl.range ≤ σ'.incl.range
  coupon {wide} (x : Bare e F m c wide) :
    ∃ w : IsoA x.O.seed (x.hall.w (tUnit _)),
      ∀ {pose} (u : Paid e F m c t a pose) {y i k Z} (σ : Slip x u i k) (_ : k.fee = y)
        (g : Mor Z x.O.seed),
        Wh t U F a m c c x.O.root y g →
          Party.Shows (y := x.hall) (u := i) σ.incl.range (tUnit _) (g ≫ₐ w.hom)

class TundraLaw : Prop where
  grant {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    {t : Narrow (f.years I)} {F a m p s}
    (hb : t.Backed U F a m p s) (e : Spool f U) (c : Seal.Mode) :
    Tundra t e F a m c

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
