module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Live.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Outlook
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Engagement
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Gates

/-!
# Year activation: entering vetting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Lander Author
open scoped Ac

variable {I : Type} {U : UFrame I}
  {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape T D} {b : Album x U}

open Ministry PIT

namespace Year

abbrev knobs (U : UFrame I) : Dials I := ⟨5,2,fun _ => Tokens.Steps,RoleSpare U⟩


lemma gates (a : Year b P) : Gates (a.still.wheel P.F (knobs U)) :=
  ⟨by change (1:ℚ) < 2; norm_num, rfl, rfl⟩

namespace Live

open CategoryTheory.Langlands

variable [LocalCore C] [SemTensor C] [TailTensor C] [Bunker.EstateAPI l.ground]
  {c : Census} {g : Sovereign}
  {a : Year b P} (ha : a.Live)
  {q : Plot P} (hq : q.Approved c g) (o : q.Outlook)
  (warm : T.Warm (b.H.ore S))
  {dim} (lic : x.Licenses b.H (c.emblem l) dim)
include ha hq o warm lic

lemma engaged :
    ∃ f, a.still.Engaged b.H (c.emblem l) dim q.e f P.F := by
  obtain ⟨_,clear,sub⟩ := ha.clear
  exact ⟨_,warm,clear.fits,clear.booked,lic.wages clear.booked,ha.w,sub,
    ha.good.slots,ha.covers,o.revered.valid _,
    (Allows.honest ha.good (show Allows c P q.e.P from ⟨q.H,hq.head,rfl⟩)).2.2⟩

end Live
end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
