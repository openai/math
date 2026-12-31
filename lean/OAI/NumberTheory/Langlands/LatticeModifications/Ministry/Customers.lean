module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Applicant
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices

/-!
## Customers, width records
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

variable {A : R.Year I → Tokens}

lemma Customer.ord [PrintingKit]
    (slack : Slack r)
    {x : Qty} {m : R.Year I → Marker}
    (mark : OrdMark (wide R r) x A m) : Customer r A := by
  have ord := Slices.ord (zero_le_one.trans slack.pad.le) slack.pad slack.trim mark
  exact {
    attained := PIT.Station.attained_near mark.width
    steady := ord.mono fun _ o =>
      ⟨PrintingKit.ord o, PIT.Station.attained_near o.width⟩
    solo := ord.mono fun _ o => Or.inl ⟨_, _, o⟩
  }

lemma Leaf.applicant_post [PrintingKit] {w : Leaf r e R} {Q : Floor r h e} {j : R.Aperture}
    (slack : Slack r)
    {m : R.Year I → Marker}
    (post : (w.annual Q u).Post j A m) : w.Applicant j A :=
  ⟨post.mark.elim fun _ => Customer.ord slack, post.ok.1, post.ok.2⟩

lemma Customer.tendsto (a : Customer r A) :
    Tendsto (fun t => temp r (A ∘ Prod.mk t)) R.U.f (𝓝 (temp (wide R r) A)) := by
  refine (Slices.tendsto_year_iff ?_).mp a.attained.tendsto
  exact a.steady.mono fun _ g => g.attained.tendsto

lemma Customer.tendsto_badge [PrintingKit] {Q : Floor r h e} (a : Customer r A)
    (q : Q.Basic) :
    Tendsto (fun y => r.here (A y).pay.width) (R.frame r.U).f (𝓝 (temp (wide R r) A)) := by
  refine (Slices.tendsto_year_iff ?_).mpr a.tendsto
  exact a.steady.mono fun _ g => (PrintingKit.claims q.printing).width g.toPlainPage g.attained.tendsto

lemma Customer.tendsto_pigment [PrintingKit] {Q : Floor r h e} (a : Customer r A)
    (q : Q.Basic) (w : Leaf r e R) (j : R.Aperture) :
    Tendsto (fun y => w.paint (r.here (A y).pay.width, Drift.seq j y.1))
      (R.frame r.U).f (𝓝 (w.pigment j A)) := by
  have hj : Tendsto (fun y : R.Year I => (Drift.seq j y.1 : ℝ)) (R.frame r.U).f
      (𝓝 (Drift.limitHom _ j)) := (Slices.tendsto_year_iff
        (.of_forall fun _ => tendsto_const_nhds)).mpr (Drift.tendsto j)
  exact (w.paint.continuous_of_finiteDimensional.tendsto _).comp ((a.tendsto_badge q).prodMk_nhds hj)


lemma Customer.page [PrintingKit] {Q : Floor r h e} (a : Customer r A)
    (q : Q.Basic) :
    ∀ᶠ y in (R.frame r.U).f, payOK r.F (Q.D.tray y.2) (A y).pay ∧
      Reads Q.b (Q.year y.2) (A ∘ Prod.mk y.1) (A y).pay :=
  R.U.eventually_prod.mpr <| a.steady.mono fun _ g =>
    (PrintingKit.claims q.printing).page g.toPlainPage

namespace Leaf.Mates

variable {Q : Floor r h e} {w : Leaf r e R}
variable {B C : R.Year I → Tokens} {k j : R.Aperture}

lemma cat (p : w.Mates k A j B C) :
    ∀ᶠ y in (R.frame r.U).f, CatWords (A y) (B y) (C y) := by
  obtain ⟨_, _, _, f, u⟩ := p.marked
  exact (f.disj.and u).mono fun _ h => ⟨h.1,h.2.symm⟩

lemma cat_pay (p : w.Mates k A j B C) :
    ∀ᶠ y in (R.frame r.U).f, CatWords (A y).pay (B y).pay (C y).pay :=
  p.cat.mono fun _ => CatWords.pay

lemma reads [PrintingKit] (p : w.Mates k A j B C) (q : Q.Basic) :
    ∀ᶠ y in (R.frame r.U).f, ReadsMul Q.b (Q.year y.2)
      (A ∘ Prod.mk y.1) (B ∘ Prod.mk y.1) (C ∘ Prod.mk y.1)
      (A y).pay (B y).pay (C y).pay := by
  apply R.U.eventually_prod.mpr
  filter_upwards [p.left.steady, p.right.steady, p.product.steady, R.U.eventually_prod.mp p.cat]
    with _ a b c cat
  exact (PrintingKit.claims q.printing).mul a.toPlainPage b.toPlainPage c.toPlainPage cat

lemma lag [PrintingKit] (p : w.Mates k A j B C) (q : Q.Basic) (slack : Slack r) :
    ∀ᶠ y in (R.frame r.U).f, lags (Q.D.tray y.2) (B y).pay (A y).pay := by
  obtain ⟨m, x, mark, f, -⟩ := p.marked
  apply R.U.eventually_prod.mpr
  have ord := Slices.ord (zero_le_one.trans slack.pad.le) slack.pad slack.trim mark
  filter_upwards [ord, p.right.steady, Slices.fits f] with _ o b fit
  exact (PrintingKit.claims q.printing).slow o b.toPlainPage fit

end Leaf.Mates
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
