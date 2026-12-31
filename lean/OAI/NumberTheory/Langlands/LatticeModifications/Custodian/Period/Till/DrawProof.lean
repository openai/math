module

import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till.Draw
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Still
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.TillProof
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Reserve

/-!
# Mirrored comparison at two tills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till

open Filter PIT Supply Lander Wall Teller
open Pillar (Orchard Annual Cash addC Button)
open scoped Ac

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v w : Viewer M} {h : Holders v.lamp} {g : Holders w.lamp}
    {P : Counter S s.F}
    {a : Till s v h P} {k : a.era.Mount g} {u : ℝ → Sun M}

variable [PeriodKit]

omit [PeriodKit] in
lemma scalar_compatible (x : a.Opened) (t) : Compat s (a.era.scalar t) :=
  x.bank.sleeve.mono fun _ r => r.valid.compat _

omit [PeriodKit] in
lemma rear (x : a.Opened) {d} (le : d ≤ a.era.W) :
    ∃ y : a.deposit.office.Cleat, Compat s y.scalar ∧
      (a.era.scalar (a.era.W - d) = y.scalar ∨
        (d = a.era.W ∧ ∀ P : PIT.Plate v.lamp, P.pull y.scalar = P)) := by
  rcases le.lt_or_eq with e|e
  · exact ⟨⟨_,_,x.acts _ (sub_pos.mpr e)⟩, scalar_compatible x _, .inl rfl⟩
  · refine ⟨⟨fun _ => .id _,⟨fun _ _ => aid _⟩,?_⟩,?_, .inr ⟨e,?_⟩⟩
    · intro i X
      simp [Sun.acts]
    · exact .of_forall fun i X Y => (Active.wr_aid (v.lamp i).eye.active X Y).symm
    · intro P
      funext i A
      exact Mor.aid_pull _

lemma Twin.telescope [PrintingKit] (z : a.Twin k)
    (l : a.Opened) (r : (a.resize k u).Opened) :
    Office.Telescopes a.deposit.office (a.resize k u).deposit.office
      s P.ledger.heading (a.era.W / k.W) := by
  obtain ⟨y,c,p⟩ := rear r z.wide
  refine ⟨z.mask, div_nonneg l.ready.window.le r.ready.window.le,
    ⟨_,_,r.acts _ l.ready.window⟩, y,
    fun d b => (a.era.castPanel g (a.salary.recipe.due d b)).screen,
    1, ?_, scalar_compatible r _, c, ?_⟩
  · filter_upwards [z.eye] with i t
    obtain ⟨p,v⟩ := t
    exact ⟨p,fun _ _ _ => v _⟩
  · intro x d live
    exact z.paired.focus l.bank.toGood r.bank.toGood
      (fun o => r.post o) (l.live live).valid l.ready.window.le z.wide p

lemma Twin.capital [TillKit] (z : a.Twin k)
    (l : a.Opened) (r : (a.resize k u).Opened) :
    (a.resize k u).deposit.Capital a.reel := by
  intro x d live
  refine ⟨(TillKit.active r).reserve.reliable (r.white live) (r.live live) ?_,
    ((TillKit.active l).reel _ _ live).2⟩
  intro t pos
  exact z.paired.finances l.bank.toGood r.bank.toGood
    (live_scale l.bank.sound (l.live live) pos).valid

theorem drawLaw [PrintingKit] [TillKit] : DrawLaw where
  shared l r z :=
    ⟨z.telescope l r, _, (TillKit.active l).reel, z.capital l r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
