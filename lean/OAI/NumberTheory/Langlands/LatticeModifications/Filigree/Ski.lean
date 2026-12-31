module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna

/-!
The epoch clinic under point-pressure and price hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter KH Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {w : Dose o l} {g : Rise l Unit} {j : ℕ}
  {H : Legend.Patch l} {a : District g} {D : Daylight S}
  {K : Set S.clock.Color} {f : Face} {q b : ℚ}

/-- Closure inputs for Clinic; day deployments. -/
structure Ski (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop where
  balm : Balm o l D
  patrician : o.Patrician H
  bright : o.Bright l D
  prism (w : Dose o l) : w.r.Valid w.U w.A → w.r.Prismatic w.U w.A w.cap
  gales (w : Dose o l) : w.r.Valid w.U w.A → w.r.Gales w.U w.A ⊤ w.cap

variable {M : Type} {s : Coffer g M}

namespace Ski

section
variable (day : Ski o D H)
  (snd : a.Sound D H) (cut : a.Cut s)
  (test : Tested a K f j q b w)

include snd cut test in
omit [VelocityKit] [Serre.Available] in
private lemma good (m) : Morning D w.U w.T f ((s.mint m).fleck w.T j) q :=
  test.host.morning snd cut test.qpos (by linarith [test.cap, snd.pos K]) m

include day test in
lemma trip : Nonempty (Trip w g j) := by
  have := test.ci
  exact ⟨day.bright.valid test.legal,Viewport.one w.U,rfl,test.slots,test.host.pins⟩

include day snd cut test

private lemma mine {P : Province l} {u : Gallery P}
    (showcase : a.Shows H u)
    (t : Trip w g j) {L} (quiet : Gale.level w.votes < L) :
    Mine t a s (Set.range (showcase.bill test.host.belt)) b L where
  ord := snd.ordinary
  prismatic := day.prism w test.legal
  gale := day.gales w test.legal
  level := quiet
  cut := cut
  moor m := Trip.moor (s.earns cut _) (good snd cut test m)
  crated m _ _ hd _ := by
    have := test.ci
    obtain ⟨-,-,ord,native,_,_,_,light,-⟩ := good snd cut test m
    exact (day.bright.roof test.legal ord test.slots native light t.large).has hd _
  steady := test.steady
  price := showcase.exact_price _ test day.patrician t

private lemma bought (t : Trip w g j)
    (m) (v : w.Cuts) (r : w.Bought ((s.mint m).fleck w.T j) b v) :
    ∃ k c, Receipt t a (s.mint m) k b c ∧ ∀ᶠ i in w.U.f, k i ≤ v i := by
  have := test.ci
  obtain ⟨k,wax,le⟩ := r
  have sunny := good snd cut test m
  obtain ⟨c,p⟩ := receipt (t := t) (Trip.moor (s.earns cut _) sunny)
    (Balm.covers day.balm test sunny) wax
  exact ⟨k,c,p,le⟩

end

theorem clinic [BeaconAPI.{0}] [Wall.MatchAPI] (day : Ski o D H) :
    Clinic o D H where
  upper snd test _ _ z k earn morning wax := by
    have := test.ci
    obtain ⟨_, -, _, cut⟩ := snd.hasMint
    obtain ⟨_,_,h⟩ := snd.hasVenue
    obtain ⟨t⟩ := day.trip test
    exact (day.mine snd cut test h t (lt_add_one _)).upper test.pos'
      (h.deep _) (h.fluid test.host.belt)
      z k (fun m => receipt (Trip.moor (earn m) (morning m))
        (Balm.covers day.balm test (morning m)) (wax m))
  lower {g a M s P u} snd cut h K f j q b n C ε hp := by
    by_cases pre : Belt g K ∧ 0 < (b : ℝ)
    · obtain ⟨P',L,cp,inside⟩ := palette pre.1 C a
      obtain ⟨R,scan⟩ := mine_lower (h.fluid pre.1) cut (h.deep pre.1)
        pre.2 cp (Set.mem_range_self n) L ε hp
      refine ⟨R, fun w test qty v got => ?_⟩
      have := test.ci
      obtain ⟨mem,q⟩ := inside test qty
      have use (t : Trip w g j) := scan (day.mine snd cut test h t q) mem v
        (fun m hm => day.bought snd cut test t _ _ (got m hm))
      obtain ⟨t⟩ := day.trip test
      exact ⟨(use t).2, fun ht r width =>
        (use ⟨ht,r,funext width,t.slots,t.pins⟩).1⟩
    · exact ⟨∅,fun _ test => (pre ⟨test.host.belt,test.pos'⟩).elim⟩

end Ski

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
