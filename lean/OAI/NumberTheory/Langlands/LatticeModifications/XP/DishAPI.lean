module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-! # Paid palette overlap -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory Supply PIT Emission Lab

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}

def DishEcho (t u : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) :=
  ∀ w y, Live F a w y →
    OrdLE (m.station U F) w ((t.duo F a m).hi y) ((u.duo F a m).hi y) ∧
    OrdLE (m.station U F) w ((u.duo F a m).hi y) ((t.duo F a m).hi y)

class DishLaw : Prop where
  pass [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t u : Narrow x} {U : UFrame I}
    {F G : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ} {z : Seal.Mode}
    {p : Route (Option F) (Option G)}
    (sub : F ⊆ G) (slots : F.slots = G.slots) (j : (x.stage U).Includes F m G m)
    (ht : t.Backed U F a m b s)
    (mid : u.Backed U F a m b s)
    (hu : u.Backed U G a m b s)
    (echo : DishEcho t u U F a m)
    (map : ∀ w y, p (duo w y) = duo (F.route G w) y)
    (ad : (u.venue U G a m z).P.Admits (wedge F a).cone p) :
    ∃ F' : (t.venue U F a m z).C ⟶ (u.venue U G a m z).C,
      (t.venue U F a m z).Passport (u.venue U G a m z) p 1 F' ∧
      Nonempty ((t.gadget U F a m z).g.post F'.h ≅
        (u.gadget U G a m z).g.pre (j.seeds F.plainHead.eff))

end OAI.NumberTheory.Langlands.LatticeModifications.XP
