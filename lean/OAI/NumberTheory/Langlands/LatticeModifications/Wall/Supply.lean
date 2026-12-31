module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TailAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.CloudReady.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Alights
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Globe.Lamp
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.NimbusLedger
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch.Sale
import OAI.NumberTheory.Langlands.Plaque.Geo.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Sunny

/-!
# Dispatch sales from the geometry

Given a reservoir meeting the usual obligations, each epoch accepted
at a globe (including the ordinary setting), with its canonical trace,
is ready to test upstairs. Its active lamps satisfy the auction
criterion.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Campaign
open scoped Flume

section

variable {R : Roster} {D : Setting R} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F} {t : unitBall F.K} {O : Layer S} {T : Trait S}
  {M : Model O T} {r : Reading D O} {w : D.Cloud}

private lemma post_rain (c : M.Calibrated r t C)
    (c' : M.Calibrated (r.upstairs w) t C) (d) :
    M.post (r.upstairs w) t C d = (M.post r t C d) ∘ w.overcast.rain := by
  funext s x
  obtain ⟨f, rfl⟩ := Scene.strings_surjective x
  obtain ⟨p, hp⟩ := (c'.unique f.pilot s).exists
  have h : M.Arrived r t f.pilot (w.overcast.rain s) p := ⟨hp.1, hp.2, hp.3⟩
  exact DFunLike.congr_fun ((c'.read_spec f hp).trans (c.read_spec f h).symm) d

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

/-- Parameterize over ordnance with setting definitionally equal to the ordinary one. -/
public abbrev Ordnance.publicOrd (A : Ordnance Q) : Ordnance Q :=
  { A with D := l.setting B }

/-- Same parametrization at any globe. -/
public abbrev Ordnance.globeOrd (A : Ordnance Q) (G : l.Globe B) : Ordnance Q :=
  { A with D := G.setting }

namespace Reservoir.Aquifer.Fits

attribute [local instance] ordinaryAction
private def vol {R : Roster} (K : Subgroup R.JAll) := R.Haar.real K

attribute [local instance] ordinaryActOnStrings
attribute [local instance high] ordinarySMul

open Ordnance Sampling

private lemma fee_vol [HaveLocale] (G : l.Globe B) :
    PlaqueRoot.fee vol = priceIndex (patch := G.plaques) := by
  let := l.action
  let := l.jointAct B
  funext s
  exact congrArg (· / _) (G.sandwich.mass s.S)

private lemma sell [HaveLocale] (G : l.Globe B) (w : G.setting.Cloud)
    {f g : Sticker G.setting.plaques C.Strings} {c d}
    (hf : f.Regular C.ball c) (hg : g.Regular C.ball d)
    {T : Booth w.plaques C.Strings} (ball : T.ball = C.ball)
    {ω} (sale : T.OpenForSale (VG l.field.K) (PlaqueRoot.fee vol) Q.dim ω)
    {m : Lens C} (flash : m.Flashes T (f ∘ w.overcast.rain) (g ∘ w.overcast.rain) 1) :
    ∃ T, DispatchSale (C := C) (patch := G.plaques) T ω ∧ m.Flashes T f g 1 := by
  obtain ⟨T, b, h, s⟩ := sells_under w.overcast vol (fun _ => ENNReal.toReal_nonneg)
    hf hg ball sale.sellable flash
  rw [fee_vol G] at s
  exact ⟨T, ⟨b, s⟩, h⟩

variable [Flume] [HaveLocale] {r : Reservoir}

/-- Upstairs epoch with unchanged crops for rigs from downstairs. -/
private lemma issueCloud (f : wellspring.Fits r) (G : l.Globe B)
    (A : Ordnance Q) {e : (A.globeOrd G).Epoch} (he : r.accept G.trace e)
    (w : (A.globeOrd G).D.Cloud) :
    ∃ ν, w.setting.weight ν = PlaqueRoot.fee vol ∧
      ∃ e' : ((A.globeOrd G).upstairs w).Epoch, r.accept ν e' ∧
        ∀ X : (A.globeOrd G).Rig, e'.ledger.crop (X.upstairs w) = e.ledger.crop X := by
  obtain ⟨ν, a, p, u⟩ := w.agree G
  have hi := f.high he
  obtain ⟨e', he'⟩ := f.issue ((A.globeOrd G).upstairs w) ν (f.one he) hi a
  refine ⟨ν, funext p, e', he', fun X => ?_⟩
  rw [(f.takes he').2, (f.takes he).2]
  exact congrArg X.M.skiff.revenue (X.r.upstairs_rate u)

public theorem cloudReadyGlobe (f : wellspring.Fits r) (G : l.Globe B)
    (A : Ordnance Q) {e : (A.globeOrd G).Epoch} (he : r.accept G.trace e) :
    (A.globeOrd G).CloudReady e.ledger := by
  refine ⟨?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · let := l.action
    let := l.jointAct B
    obtain ⟨_, o, w, _⟩ := G.sandwich.overcast_strong (l.joint_ok B)
    exact ⟨⟨_, o⟩, w⟩
  · obtain ⟨_, _, e', _⟩ := f.issueCloud G A he w
    exact e'.armed
  · obtain ⟨_, _, _, he', _⟩ := f.issueCloud G A he w
    exact (f.takes he').1
  · obtain ⟨ν, _, _, he', crop⟩ := f.issueCloud G A he w
    rw [(f.takes he').2] at crop
    exact ⟨ν, f.average he', crop⟩
  · obtain ⟨_, _, e', _⟩ := f.issueCloud G A he w
    exact e'.body

public theorem auctionGlobe (f : wellspring.Fits r) (G : l.Globe B) (g : r.Alights)
    (A : Ordnance Q) {e : (A.globeOrd G).Epoch} (he : r.accept G.trace e)
    {t} (h : (A.globeOrd G).Active C t) (X : (A.globeOrd G).Rig) :
    Statute.Auction X (G.lamp X.M X.r t C (e.ledger.crop X)) := by
  intro w L d b o m ok x ε hx heps
  -- Activate upstairs; the same Lens passes.
  obtain ⟨ν, wt, e', he', crop⟩ := f.issueCloud G A he w
  have h' : ((A.globeOrd G).upstairs w).Active C t := ⟨h.1, h.2, h.3, h.4⟩
  let Y := X.upstairs w
  have rain (d) : Y.M.post Y.r t C d = (X.M.post X.r t C d) ∘ w.overcast.rain :=
    post_rain (e.cal h X) (e'.cal h' Y) d
  have ok' : Y.M.accepts Y.r t C L m := by
    obtain ⟨p, D, eq, s⟩ := ok
    exact ⟨p, D, eq, by rw [rain]; exact fun _ => s _⟩
  -- Sell sampler upstairs at the hinted budget.
  let J := L - X.farm.cl d
  let s := G.lamp X.M X.r t C (e.ledger.crop X)
  have money : tab (e'.ledger.crop Y) (d - b) J < s.charge d b J + ε := by
    have eq : tab (e'.ledger.crop Y) (d - b) J = s.charge d b J := by
      rw [crop X]
      simp only [tab, map_sub, sub_pos]
      rfl
    rw [eq]
    exact lt_add_of_pos_right _ heps
  obtain ⟨T, ball, sale, flash⟩ := e'.sale h' (g he' h') o hx money rfl ok'
    (by rw [sub_self]; exact Y.farm.special.gd.weak.zero_mem)
  rw [wt] at sale
  rw [rain d, rain b] at flash
  -- Regular stickers downstairs (shave via coin), then transfer sale.
  have k := g he h X
  obtain ⟨_, rb⟩ := k.regular b
  obtain ⟨coin, -, cost⟩ := Keeper.coin h (e.cal h X) x
  obtain ⟨_, rd⟩ := k.regular (d - coin)
  rw [map_sub, cost] at rd
  exact sell G w rd rb ball sale flash

public theorem cloudReady (f : wellspring.Fits r)
    (A : Ordnance Q) {e : A.publicOrd.Epoch} (he : r.accept (l.trace B) e) :
    A.publicOrd.CloudReady e.ledger :=
  f.cloudReadyGlobe (l.urban B) A he

public theorem auction (f : wellspring.Fits r) (g : r.Alights)
    (A : Ordnance Q) {e : A.publicOrd.Epoch} (he : r.accept (l.trace B) e)
    {t} (h : A.publicOrd.Active C t) (X : A.publicOrd.Rig) :
    Statute.Auction X (X.M.lamp X.r t C (e.ledger.crop X)) :=
  f.auctionGlobe (l.urban B) g A he h X

end Reservoir.Aquifer.Fits
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
