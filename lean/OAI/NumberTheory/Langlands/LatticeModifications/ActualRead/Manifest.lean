module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActualRead.Earned
public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Iridescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe.Market.Winner
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Tailor
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Payout
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.Low.Door.Basic

/-!
# Year capsule

Some central assertions for the arithmetic ingredients of economic
measurements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ActualRead

open Supply Lander Author _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Reckoner AssayRun TokensMS _root_.Filter _root_.Topology
open scoped Ac WindowOp
attribute [local instance] Podium.minusQ
set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Backdrop} [QLinear B.N] {G : Foundry B S}
  {H : Fleet B.rates p} {s : G.Shop}
  {M : Actual B p} (h : M.Warranty s l H)
  {I : Type} {U : UFrame I} {b : Album h.tape U} (a : b.Snap)

local notation "post" => a.shooting
local notation "σ" => a.t.sched
local notation "mach" => b.run.years.machine a.m
local notation "arm" => M.toPodium.armor
local notation "q" => B.gears

section
variable (M) (G)

/-- Length in Viewer at any window. -/
abbrev viewed (d : Size) (x : (arm).B.N) := len _ (((arm).eye d).eval x)

/-- Ribbon wire in actual Armor. -/
abbrev ribbon (T : Tray) (A : Badges) :=
  M.toPodium.wire (G.ribbon.v (A.withZoom T.badgeZoom))

end

section

variable (L : Loupe I) (i : I)

local notation "r" => a.m i

/-- Credentials in the individual year `i` when on this design trial. -/
structure Register : Prop where
  matches' : Matches h a i
  recorded : Recorded h post i
  quotes : (tailor h).Quotes s r
  w2 (d : Size) : PartialRecipe ((actor h).year d) r ((actor h).chart r).weave
  flat : ((actor h).chart r).weave.Flat (r).tray.badges
  split : ((mach).R i).book.SlotSplit (r).tray.kit.tokens
  physical : PaidOut (M.issuer h.polished) h.polished.back s r

  market : L.Market i r q σ
  letters (A : Badges) : shade r A = L.letters A i

  ribbon_rank (d : Size) (A : Badges) :
    viewed M d (ribbon G M (r).tray A) = factor r A
  length (d : Size) (A : Badges) (sub : A ⊆ L.pool) :
    viewed M d (((post).b i).v A) = factor r A * rk (seed r A)

  denominator (A : Badges) : 0 < factor r A * L.rankUnit i q A σ
  price
    (J : Tokens) (m : Marker) (A : Badges)
    (sub : J ⊆ (r).tray.kit.tokens)
    (slots : ∀ t ∈ J, t.slot ∈ m.slots)
    (mark : (r).tray.kit.Marked J m)
    (lo : (r).tray.base J ⊆ A)
    (hi : A ⊆ (r).tray.base J ∪ ((r).tray.dust J).biUnion fun j => j) :
    A ⊆ L.pool ∧ m.slots = A.slots ∧ L.First i A m.badge ∧
    (r).scale.unit m = factor r A * L.rankUnit i q A σ

omit [GenericKit] [Wires.ExtensionKit] [VelocityKit] in
private theorem iso {C : Ac} {x y x' y' : C} {u : Mor x y} {v : Mor x' y'}
    (e : ArrowEq u v) : v.IsIso → u.IsIso := by cases e; exact id

omit [VelocityKit] in
private theorem viewed_eq (d : Size) (x : (arm).B.N) :
    viewed M d x = (arm).B.rank x :=
  (((arm).eye d).len_eval x).trans (one_mul _)

private theorem register (yr : Recorded h post i) (mk : L.Market i r q σ) :
    Register h a L i := by
  have := printedKit
  have k := (desk h).key
  have quotes := k.quotes yr.sound
  have w2 := fun d => partialRecipe h.ready.on k.shiny.toReady d yr.sound
  have letters (A : Badges) : shade r A = L.letters A i :=
    congrArg A.withZoom mk.zoom
  refine {
    matches' := spark _ _ _ (congrArg Script.Record.tray yr.back.symm)
    recorded := yr
    quotes
    w2
    flat := k.shiny.flat _ yr.sound
    split := ?_
    physical := paidOut _ _ _ _ h.ready k yr.sound
    market := mk
    letters
    ribbon_rank := ?_
    length := ?_
    denominator A := mul_pos (yr.original.positive A) (Loupe.rankUnit_pos q σ)
    price := ?_ }
  · intro A D E cat sub dis
    exact iso ((w2 (aperture h b)).agrees.mul cat sub)
      (Tray.slotSplit mk.names quotes.chips.signed_sep cat sub dis)
  · intro d A
    rw [viewed_eq]
    exact (h.aligned _).trans (h.ready.calibration _)
  · intro d A sub
    erw [viewed_eq]
    have vol := yr.original.volume A 1 (mk.badges.symm ▸ sub) one_pos
    rw [one_mul] at vol
    exact ((M.toPodium.gate h.polished.back).rank_eq (((post).b i).v A)).symm.trans vol
  · intro J m A sub slots mark lo hi
    obtain ⟨pool,ss,first,price⟩ := mk.winner sub slots mark lo hi
    refine ⟨pool,ss,first,price.trans ?_⟩
    rw [factor, letters]
    exact (Loupe.passive_factor first (B.fuel S) σ).symm

end

/-- Epoch credentials on a palette. -/
structure Campaign (f : Face) (i : I) : Prop where
  design_eq : projection post i = design a.d i
  calibrated : (projection post i).Calibrated f
  self : Register h a (projection post i) i
  run : ∀ᶠ j in ((post).year i).f,
    projection post j = projection post i ∧ Register h a (projection post i) j
  weather : (post).Weather f i a.t
  fair {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j in ((post).year i).f, (projection post i).Fair S q j σ ε
  report {A : Badges} (sub : A ⊆ (post).mask i) (ne : A.Nonempty) :
    Slip (o := M.outpost) (projection post i) f (post).T a.t A
      (fun j => seed ((post).back j) A) ∧
    ∀ d : I → Size,
      Tendsto (fun j => viewed M (d j) (((post).b j).v A) /
        (factor (a.m j) A * (projection post i).rankUnit j q A σ))
        ((post).year i).f (𝓝 ((σ).harvest A))

private theorem campaign (std : (q).Standard S)
    (f : Face) (bk : (post).Booked f) (sal : Salary h post f) :
    a.Clear f ∧ ∀ᶠ i in U.f, Campaign h a f i := by
  have fits : Terrain.Fits f a.t := by
    have seasons : ∀ᶠ i in U.f, Terrain.Season ((post).year i) f (post).T := bk.winter
    obtain ⟨_, season⟩ := seasons.exists
    exact season.fits.exists.choose_spec
  refine ⟨⟨fits,bk⟩,?_⟩
  have reg : ∀ᶠ i in U.f, ∀ᶠ j in ((post).year i).f,
      projection post j = projection post i ∧ Register h a (projection post i) j := by
    filter_upwards [sal.calendar.annual, market_booked post bk] with i ann trial
    filter_upwards [ann.2, trial] with j year mk
    constructor
    · rw [projection, projection, year.1, year.2.1]
    · rw [projection_eq post bk i]
      exact register _ _ _ _ year.2.2 mk
  have here : ∀ᶠ i in U.f, Register h a (projection post i) i :=
    sal.calendar.diagonal (fun y A => Register h a ⟨y,A,(post).z⟩)
      (reg.mono fun _ ri => ri.mono fun _ rj => rj.2)
  filter_upwards [sal.assay, calibrated bk.under, here, reg] with i assay cal here' regs
  have cp : (projection post i).Calibrated f := by rwa [projection_eq post bk i]
  have weather : (post).Weather f i a.t :=
    ⟨fits.legal.climate (.of_forall fun _ => rfl),fits⟩
  refine ⟨projection_eq post bk i, cp, here', regs, weather,
    fun pos => cp.fair std (fun _ => σ) pos, ?_⟩
  intro A sub ne
  have slip := assay a.t weather A sub ne
  refine ⟨slip, fun d => slip.verdict.rank_limit.congr' ?_⟩
  filter_upwards [regs] with j pair
  have reg' := pair.2
  have pos : 0 < factor (a.m j) A := reg'.recorded.original.positive A
  change rk (seed ((post).back j) A) / (projection post i).rankUnit j q A σ = _
  rw [reg'.recorded.back, reg'.length _ _ sub,
    mul_div_mul_left _ _ pos.ne']
  rfl

/-- Frame credentials. `g`: bare appointment face or paid frame face.
In `face`, `f`; in fact works on any booking. -/
structure Manifest (g : Face) : Prop extends Worthy h a g where
  broad (d : Size) : ((arm).lamp d).Full
  standard : (q).Standard S
  face (f : Face) : (post).Booked f →
    Salary h post f ∧ a.Clear f ∧
    ∀ᶠ i in U.f, Campaign h a f i
  accurate {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in U.f, (projection post i).Fair S q i σ ε

private theorem manifest_of_worthy
    (sal : ∀ f, (post).Booked f → Salary h post f)
    (g : Face) (w : Worthy h a g) : Manifest h a g := by
  have std : (q).Standard S := by
    have := haveTrajectory
    rw [h.gears]
    exact ⟨rfl,rfl,S.okLie.chart_ok⟩
  refine
    { toWorthy := w
      broad := fun d => iridescent _ d h.rent.armor_supply
      standard := std
      face := fun f bk => ⟨sal f bk, campaign h a std f bk (sal f bk)⟩
      accurate := ?_ }
  obtain ⟨f,_,c⟩ := w.clear
  have y := sal f c.booked
  intro ε pos
  refine y.calendar.diagonal (fun frame mask i =>
    Loupe.Fair ⟨frame,mask,(post).z⟩ S q i σ ε) ?_
  filter_upwards [(campaign h a std f c.booked y).2] with i hi
  exact hi.fair pos

end OAI.NumberTheory.Langlands.LatticeModifications.ActualRead

namespace OAI.NumberTheory.Langlands.LatticeModifications.ActualRead

open Author
set_option autoImplicit false
open scoped AG.Concrete Concrete
variable [DayKit]

theorem manifest :
    ∀ t : Day, Earned t →
    ∀ p, t.S.Strong p →
    ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
    ∀ {I : Type} (U : UFrame I),
    ∀ b : Album h.tape U, b.H = t.W.fleet p → b.Range →
    b.Enlisted (t.c.emblem l) ∧
    ∀ a : b.Snap,
      (∀ g, a.Lane g → Manifest h a g) ∧
      (∀ z : a.Photo, z.Admitted (t.c.emblem l) → Manifest h a z.g) := by
  intro t ok p hp e l h I U b eq range
  obtain ⟨en, worthy₁⟩ := ((ok.activation p hp e l).2 h).2 U b eq range
  refine ⟨en, fun a => ?_⟩
  have sal := ok.salary p hp e l h U _ a.shooting
  exact ⟨fun g hg => manifest_of_worthy h a sal _ ((worthy₁ a).1 g hg),
    fun z hz => manifest_of_worthy h a sal _ ((worthy₁ a).2 z hz)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ActualRead
