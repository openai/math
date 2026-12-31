module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Settle
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Cash

/-! Coupon reading at a summer actor -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet

open PIT Supply Folio Sweep Cache Stand Stamen DG _root_.CategoryTheory
open scoped Ac

attribute [local instance] SummerLaw.db SummerLaw.bup

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}

lemma heat (s : x.Sweet U F m) : Hearth U (x.lamp m) :=
  s.setting.one

variable [Serre.Available.{0}] [SummerLaw]

local notation "T" => tome x U F m

variable (s : x.Sweet U F m)

abbrev Cue := (s.prompt .direct).Cue (s.actor .direct).action

variable {Y : Batch (x.machine m).N} (hy : Fits U (x.lamp m) Y)

variable {s}

variable {M : Type} [GeneralizedBooleanAlgebra M]

lemma mellow (v : (T).seeds.Obj) (p : (T).Token)
    {c : s.Cue} (play : c.Plays) (r : Cuisine.Recipe U (x.lamp m) M) (Ω mask : M) (ℓ : Qty)
    (w : Row M (x.venue U .direct F m).C.Obj)
    (lease : w.src ⟶ (Stand.gen x U F m).obj ((T).plus v (wick s.heat hy)))
    (earned : Earns x U m F r Ω w _ lease p ℓ (((T).box v p).mul Y)
      (Freight.cube true Y (T).stamp.batch v.1.1 p.val.box))
    {z} (f : Mor ((s.actor .direct).action ((T).X F.cone .direct v) (wick s.heat hy)) z)
    (aligned : ∃ (b : _ ⟶ w.src) (k : z ≅ w.tgt),
      (c.sit v (wick s.heat hy)).hom = b ≫ lease ∧ f ≫ k.hom = b ≫ w.cash mask) :
    (T).roll.live v p ∧ Stamen.Clear (s.gauge .direct) z p ∧
    ∀ (t : Scalar s.setting.E) (bulb : Bulb (wick s.heat hy)) δ,
      Warm (h := s.heat) s.watts bulb δ t ((T).box v p)
        (Mor.ker ((due x U m r Ω ℓ _).cash mask)) →
      Pierces (c.mod p) bulb f δ (t.app _).range := by
  let : (T).U.CI := s.ci
  obtain ⟨live,eq⟩ := earned
  let ready := s.ready .direct
  have paid := paid_of_cash ready live mask w (due x U m r Ω ℓ _) lease
    (cubemap s.heat hy v p) (eq s.mint ready.tails.toGood ready.chart)
    _ f aligned
  refine ⟨live,paid.clear,?_⟩
  have same : cubePath (h := s.heat) hy v p s.liner live = cubemap s.heat hy v p :=
    IsoA.hom_inv_seq _ _
  rw [← same] at paid
  have sett := settles_paid (h := s.heat) (l := s.liner) (w := s.watts) (r := ready)
    (e := s.actor .direct) (c := c) hy v p live rfl paid
  exact fun _ _ _ hot => capture s.liner_bare play sett hot

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet
