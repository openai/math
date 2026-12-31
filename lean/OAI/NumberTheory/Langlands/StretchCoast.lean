module

public import OAI.NumberTheory.Langlands.Earnings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.CoastLodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.WidePlate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService.CoastResize
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.ResizeFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
import OAI.NumberTheory.Langlands.Low.Door
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.Lag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights.BasisLight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeChanges
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Growth

/-!
# Uniform bounds and resizing across Booth widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
variable {r : Sash g l floor} [Serre.Available.{0}] {o : x.Slot H} {k : Census}

open AG Lab

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    [WTBasicAPI (l.roster Unit)]

open _root_.Filter

lemma widens [Album.ResizeFeeLaw] (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (side : P.win.SideLit)
    (fol : ∀ {w} (h : 1 ≤ w), (o.booth h).Folio (k.emblem l))
    (z : g.HolderClass l) (n : Seal.Mode)
    {y : ℕ → g.setup.QuakeShape} {j : ℕ} {c f : Face} {t : Terrain l y}
    (h : r.Prom t j c) (le : c ⊆ f) (fit : t.Fits f)
    {w W : ℝ} (lo : 1 ≤ w) (up : w ≤ W) :
    (P.wideFilm.lift n c f t w W).pull ((r.honor z n o).fee c f t W)
      = (w / W) • ((r.honor z n o).fee c f t w) := by
  have hi := lo.trans up
  rw [r.honor_fee z n o t h.slots f hi, r.honor_fee z n o t h.slots f lo]
  have ratio : 0 < w / W := div_pos (zero_lt_one.trans_le lo) (zero_lt_one.trans_le hi)
  have sp := v.evergreen.spots h.nonempty le fit
  have a := rdy.issue v lo sp h.toHolds
  have b := rdy.issue v hi sp h.toHolds
  have ext : (o.booth lo).ExtendsTo (o.booth hi) := by
    refine ⟨rfl, zero_lt_one.trans_le lo, up, ?_⟩
    filter_upwards [pawn_top.eventually (eventually_ge_atTop W)] with i hi
    exact (max_eq_right (up.trans hi)).trans (max_eq_right hi).symm
  have carry := Album.ResizeFeeLaw.carries side ext (fol lo) (fol hi) a.visible b.visible
    (y := (o.booth lo).run.years.asWorn) ⟨⟨_, a.age⟩, ⟨_, b.age⟩⟩ n
  have d := carry.income (rdy.state h) z
    (a.lights n).staffed (b.lights n).staffed (a.pays n) (b.pays n)
  apply (DG.DMap.collect_eq_iff _ _ _ ratio.ne').mp
  exact d


omit [GenericKit] [Serre.Available] in
private lemma atLights {B : Face} {X : Col → g.clock.Color} {f : (Col → g.clock.Color) → Prop}
    (h : ∀ᶠ Y in Service.nearLights (g := g) B X, f Y) : f X := by
  rcases h with ⟨s, hs, sub⟩
  have hx := mem_of_mem_nhds hs
  exact sub hx

lemma coast_resize [Album.ResizeFeeLaw] (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (side : P.win.SideLit)
    (fol : ∀ {w} (h : 1 ≤ w), (o.booth h).Folio (k.emblem l))
    (z : g.HolderClass l) (n : Seal.Mode) :
    P.wideService.CoastResize g n (r.honor z n o) := by
  intro b A short le s y
  refine ⟨0, Real.log p, ?_⟩
  intro lag x w W hk hz lo up
  obtain ⟨_, basis⟩ := (Service.spark_lights p short le).arcbasis l
  exact rdy.widens v side fol z n
    ⟨r.coast_holds hk hz, (atLights basis 0).1⟩ le (short.coast_fits le) lo up

lemma coast_lodge [WTUniformAPI (l.roster Unit)]
    (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (z : g.HolderClass l) (n : Seal.Mode) :
    P.wideService.service.CoastLodge g (r.honor z n o) := by
  intro b A short le s y
  obtain ⟨M, coupon⟩ := rdy.light_coupon v z n (Service.spark_lights p short le)
  refine ⟨M, 0, Real.log p, ?_⟩
  intro lag x w hk hz lo
  exact (atLights coupon (r.coast_holds hk hz) rfl le (short.coast_fits le) w lo).voucher

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped WindowOp
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {g : Foundry B S} {p : Nat.Primes}

lemma Actual.resize_sideLit (m : Actual B p) (h : m.Polished) (s : g.Shop) (l : S.Scope p) :
    (m.plate h s l).win.SideLit :=
  (m.toPodium.gate h.back).sideLit

end OAI.NumberTheory.Langlands.LatticeModifications.Place
