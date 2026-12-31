module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear

/-!
# Backed service API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory Supply DG PIT Lab Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {p : ∀ i, Lamp (x i).bench}

def Covered (x : Years K T) (U : UFrame I) (p : ∀ i, Lamp (x i).bench) : Prop :=
  ∃ u : ∀ i, (p i).Shade (x i).lamp, ∀ᶠ i in U.f, (u i).Sound

def darkFrame {B : Bench} (q : Lamp B) : q.Shade q where
  incl := .id _
  reduce _ := aid _

lemma darkFrame_sound {B : Bench} {q : Lamp B} (h : q.Balanced) :
    (darkFrame q).Sound where
  wide := h.toGood
  narrow := h.toGood
  zero := h.dark
  exact := AF.Exact.id _
  length _ := rfl
  kills _ := h.dark _
  epic _ := (IsoA.refl _).hom_epic
  ker _ := by simp [darkFrame, Lamp.deep, h.dark]
  natural _ := by simp [darkFrame]

namespace Torches

section Life
variable [Serre.Available.{0}]
  (t : Torches x p) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

structure Life (n : ℕ) : Prop where
  peer : (t.duo F a m).Peer (m.station U F) (head F a)
  keystone : Keystone (t.decree U F a m) (t.office F a m)
  sent : (t.bill U F a m).Sent (t.office F a m)
  exterior : (t.bill U F a m).Exterior
  polished : (t.bill U F a m).Polished (wedge F a).cone n
  valid : Covered x U p → ∀ c z, BP.Valid c (railPath F) (t.gadget U F a m z)

end Life
end Torches

class Service : Prop where
  beats [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {p} {t : Torches x p} {U F a m b s} :
    t.Backed U F a m b s → t.Life U F a m (F.light s)

namespace Torches

variable {t : Torches x p} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}

lemma Funds.backed {d} (h : t.Funds U F a m b s d) : t.Backed U F a m b s :=
  ⟨_,h⟩

lemma Backed.of_lit {d} {t : Narrow x}
    (k : x.Age U b s d F m) (h : t.LitUp U F a m (F.light s))
    (j : t.Joined U F m b) : t.Backed U F a m b s :=
  (funds_narrow t k h j).backed

lemma Backed.covered (h : t.Backed U F a m b s) :
    Covered x U (fun i => (x i).lamp) :=
  ⟨fun _ => darkFrame _,.of_forall (fun i => darkFrame_sound (h.choose_spec.age.lamp i))⟩

variable [Serre.Available.{0}] [Service]

lemma Backed.life (h : t.Backed U F a m b s) :
    t.Life U F a m (F.light s) :=
  Service.beats h

lemma Backed.valid {t : Narrow x} (h : t.Backed U F a m b s) (c z) :
    BP.Valid c (railPath F) (t.gadget U F a m z) :=
  h.life.valid h.covered c z

end Torches
end OAI.NumberTheory.Langlands.LatticeModifications.XP
