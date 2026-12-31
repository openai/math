module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Breeze
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Dress
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Race
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Fixture
import OAI.NumberTheory.Langlands.FinPlace.Place

/-!
# Jordan two-scale incidence: assembling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real
open Incidence Restr Filter

private lemma Fixture.zenith {b : Base} {B : FieldAt b} {n : ℕ}
    (f : Fixture B n) (h : B.Valid (2^n)) : Zenith b (f.r.place f.v) := by
  rw [f.place]
  have hp : B.v.p = b.p := by rw [Base.p, ← B.res_v, FinPlace.p_restrict]
  exact ⟨B.le, B.res_v, by rw [hp, ← B.v.card_inertiaKer]; exact h.tame⟩

theorem admits [Sparse.PackingAPI] (br : Breeze) (ww : WildRestrictionThm)
    (sp : Sparse.Theorem) (ok : LeftOk) : Admits PanelPermit := by
  obtain ⟨c, _, inc⟩ := sp
  obtain ⟨d, _, wild⟩ := ww
  refine ⟨D, by unfold D; positivity, fun b valid => ?_⟩
  apply eventually_atTop.mp
  filter_upwards [fixture_eventually b, T_top.eventually (eventually_ge_atTop c),
    T_top.eventually (eventually_ge_atTop d),
    T_top.eventually (eventually_ge_atTop (Sparse.lowOrder b.K))]
    with n fx hc hd low
  intro s B hs hB le eq P Q hP hQ Ω _ _ rate hr
  obtain ⟨f⟩ := fx B hB
  obtain ⟨r, rwild⟩ := wild f.r f.setup.request (Ω × Book.Pad Ω) rate hr
  have ambient : Climate f.r r.diagram f.v := ⟨r.valid, rwild f.v⟩
  have service (t) (ht : T n ≤ t) (setup : Sparse.Setup f.r t f.bad) :=
    inc (hc.trans ht) setup r.valid r.bounded (hd.trans ht) (rwild f.v)
  have z := f.zenith hB
  have ge := T_mono (big_ge n)
  have small : Ready f.r r.diagram f.v P n f.rail.h f.M :=
    ⟨⟨z, f.small, hP, hs, le, by rw [f.place]; exact eq⟩, valid, low,
      f.bad, f.excl, service _ le_rfl f.setup⟩
  have big : Ready f.r r.diagram f.v Q (2^n) f.rail.H f.M :=
    ⟨⟨z, f.big, hQ, hB, le_rfl, by rw [f.place, FinPlace.below_refl]⟩, valid, low.trans ge,
      f.bad, f.excl, service _ ge f.setup_big⟩
  obtain ⟨pd, hp⟩ := dress ok r.panel (n := n) (P.link Q le)
    (race br ambient f.rail f.addr small big f.sep le)
  exact ⟨pd, hp.trans r.rate_eq⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
