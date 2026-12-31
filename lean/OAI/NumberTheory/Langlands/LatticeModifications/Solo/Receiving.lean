module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gifts
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Amount
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Change

/-!
# Receiving unary appointments

Under payment policy, any qualified purchased pulse admits a reception:
it enjoys trace to the geometry under the additional hypotheses of `ReceptionAPI.trace`.
At rank need purchases on subplaques as well, to speak of Reception.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S}
  {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
  {k : Crown d} {G : Face} {j : ℕ}

lemma Pulp.CoversPanel.lifts (h : P.CoversPanel G) (z : g.Tags) :
    ∃ l, (P.gauge z G).Lifts l :=
  Classical.skolem.mp fun _ => h.surj z _

lemma resonates {s : Salon g} (w : s.Stock r) (z : g.Tags) (G : Face) :
    Oriel.Resonant s.flare (P.gauge z G) :=
  Oriel.resonant w.tour.warp

variable [HaveLocale]
variable {s : Salon g} {σ : s.L.Seal} {K : Set S.clock.Color} {f : S.FanMap}


lemma trace_coin (P : Pulp W) (f : S.FanMap) :
    (P.l.trace Unit).amount (f.coin P.l) = f.mass :=
  ((P.l.trace Unit).amount_eq (f.clopen_coin P.l)).trans (f.trace_coin _)

lemma price_card (s : Salon g) (z : g.Tags) (G : Face) (f : S.FanMap) (q : ℝ)
    (u : PIT.Qty) (y : ℚ) :
    rateCard s.flare (P.l.trace Unit) q (P.gauge z G) (f.coin P.l) u y =
      q * s.pantry.tariff P.t G f u y := by
  rw [rateCard, trace_coin, mul_assoc]
  rfl

private lemma splitFee {f₁ f₂ f₃ : S.FanMap}
    (a : f₁.Sub f) (b : f₂.Sub f) (c : f₃.Sub f)
    (dis : Disjoint (f₁.coin P.l) (f₂.coin P.l))
    (union : f₁.coin P.l ∪ f₂.coin P.l = f₃.coin P.l) :
    Split P.l f₁ f₂ f₃ :=
  ⟨a.sub_of_coin_subset (l := P.l) c (union ▸ Set.subset_union_left),
   b.sub_of_coin_subset (l := P.l) c (union ▸ Set.subset_union_right), dis, union⟩

variable [Reamp.{0}] [Serre.Available.{0}]
  [W.Installed] [Payroll W] [Desk W]
  [BookLaw] [SealLaw]
  {a : ℚ} {mode : Seal.Mode}


lemma WidthPayor.donorReception (b : WidthPayor W D r c)
    (E : P.Brief z G j k c) (panel : P.CoversPanel G)
    {I : Type} {U : UFrame I} {e : Deck U} {m v} (act : P.ActDeck G e m v)
    {o} (clear : s.pantry.Clear (o := P.out) D r K P.t G j f o)
    (al : s.L.Aligned f σ)
    (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up)
    {p : (d.A.alcove (P.gauge z G)).Bounty (((P.film P.pol).years v).venue U mode G m)}
    (grant : ∀ {f' o'}, s.pantry.Clear (o := P.out) D r K P.t G j f' o' →
      s.L.Aligned f' σ →
      Palm.Grant mode p ((P.lights P.pol o' v).gadget U G a m mode)
        (tariff S.clock.totalDim)
        (Palm.fares d.A (P.gauge z G) s.L.weave σ (f'.coin P.l))) :
    ∃ adm,
      Reception s.flare σ (P.l.trace Unit) 1 (f.coin P.l) a
        ((P.plate P.pol).buttons v) (fun _ => S.clock.totalDim)
        adm p ∧
      adm (f.coin P.l) (P.lights P.pol o v) := by
  have ig := (b.port P.toDonor).ignition
  have w := act.watch (b.port _).warrant E.viable.toFits
  refine ⟨(fun M t => ∃ f' : S.FanMap, f'.Sub f ∧ M = f'.coin P.l ∧
    ∃ o', s.pantry.Clear (o := P.out) D r K P.t G j f' o' ∧
      t = P.lights P.pol o' v), ?_, f, Set.Subset.rfl, rfl, o, clear, rfl⟩
  refine ⟨E.cut.usable, ⟨k.epoch⟩, E.valid panel, panel.lifts z, ⟨f.clopen_coin P.l, f.fixed_coin P.l⟩, up,
    ⟨_, (grant clear al).pays⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hg
    obtain ⟨f', sub, eq⟩ := f.change P.l hg.1.1 hg.1.2 hg.2
    obtain ⟨o', ok⟩ := clear.toGate.serve ig.fuel f'
    exact ⟨_, f', sub, eq.symm, o', ok, rfl⟩
  · rintro _ _ _ ⟨_, _, rfl, _, ok, rfl⟩
    exact b.port.backing E.viable ha act ok
  · rintro _ _ _ _ _ _ _ dis ⟨_, s₁, rfl, _, h₁, rfl⟩ ⟨_, s₂, rfl, _, h₂, rfl⟩
      ⟨_, s₃, eq, _, h₃, rfl⟩ u y live
    exact h₃.cloven h₁ h₂ ig w (splitFee s₁ s₂ s₃ dis eq) ha live
  · rintro _ _ _ ⟨f', _, rfl, _, ok, rfl⟩
    exact ⟨_, _, ok.brilliance ig w ha, fun u y _ => by rw [price_card, one_mul]⟩
  · rintro _ _ _ ⟨f', sub, rfl, _, ok, rfl⟩
    exact indemnity (grant ok (al.sub sub))

lemma WidthPayor.reception (b : WidthPayor W D r c)
    (E : P.Brief z G j k c) (panel : P.CoversPanel G)
    {H : ℝ} (h : 1 ≤ H) {e m} (act : P.ActDeck G e m (fun _ => H))
    {o} (clear : s.pantry.Clear (o := P.out) D r K P.t G j f o)
    (al : s.L.Aligned f σ)
    (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up) :
    ∃ adm,
      Reception s.flare σ (P.l.trace Unit) 1 (f.coin P.l) a
        ((P.plate P.pol).buttons (fun _ => H)) (fun _ => S.clock.totalDim)
        adm (P.widthWage z G j k mode h e m) ∧
      adm (f.coin P.l) (P.lights P.pol o (fun _ => H)) :=
  b.donorReception E panel act clear al ha up fun ok aligned =>
    b.grant E h act ok aligned ha mode mode

lemma Payor.rankReception [Gusts W] (b : Payor W D r c)
    (E : P.Brief z G j k c) (panel : P.CoversPanel G)
    {I J : Type} {U : UFrame I} {V : UFrame J} {q : U.Branch V} {w}
    (far : q.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i)
    {o} (punch : P.Punch D r s.pantry K G j f o)
    (sub : ∀ f' : S.FanMap, f'.Sub f → ∃ o', P.Punch D r s.pantry K G j f' o')
    (al : s.L.Aligned f σ)
    (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up) :
    ∃ adm,
      Reception s.flare σ (P.l.trace Unit) P.vol⁻¹ (f.coin P.l) a
        (P.seat.dials I) (fun _ => S.clock.totalDim)
        adm (P.rankWage z G j k mode q w i) ∧
      adm (f.coin P.l) (P.seat.lights o I) := by
  have deck := Pulp.rankDeck fit E.ne
  refine ⟨(fun M t => ∃ f' : S.FanMap, f'.Sub f ∧ M = f'.coin P.l ∧
    ∃ o', P.Punch D r s.pantry K G j f' o' ∧ t = P.seat.lights o' I),
    ?_, f, Set.Subset.rfl, rfl, o, punch, rfl⟩
  refine ⟨E.cut.usable, ⟨k.epoch⟩, E.valid panel, panel.lifts z, ⟨f.clopen_coin P.l, f.fixed_coin P.l⟩, up,
    ⟨_, b.pays E far fit mode⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hg
    obtain ⟨f', ss, eq⟩ := f.change P.l hg.1.1 hg.1.2 hg.2
    obtain ⟨o', ok⟩ := sub f' ss
    exact ⟨_, f', ss, eq.symm, o', ok, rfl⟩
  · rintro _ _ _ ⟨_, _, rfl, _, ok, rfl⟩
    exact b.port.rankBacking E.viable ha deck ok
  · rintro _ _ _ _ _ _ _ dis ⟨_, s₁, rfl, _, h₁, rfl⟩ ⟨_, s₂, rfl, _, h₂, rfl⟩
      ⟨_, s₃, eq, _, h₃, rfl⟩ u y live
    exact Pulp.Punch.rank_cloven h₃ h₁ h₂ (b.port _) E.viable.toFits E.viable.duty.gust
      deck (splitFee s₁ s₂ s₃ dis eq) ha live
  · rintro _ _ _ ⟨f', _, rfl, _, ok, rfl⟩
    exact ⟨_, _, b.port.rankBrilliance E.viable ha deck ok,
      fun u y _ => by rw [price_card, Pulp.tariff, div_eq_inv_mul]⟩
  · rintro _ _ _ ⟨f', ss, rfl, _, ok, rfl⟩
    exact indemnity (b.rankGrant E far fit ok (al.sub ss) ha mode mode)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
