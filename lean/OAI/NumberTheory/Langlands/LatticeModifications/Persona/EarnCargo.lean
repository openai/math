module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Earn
public import OAI.NumberTheory.Langlands.LatticeModifications.CargoAuth
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.TenancyLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kindling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Auditor
import OAI.NumberTheory.Langlands.LatticeModifications.SummerMeter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.AuditApplication

/-!
# Measurements at stationary Persona configurations

Price, ignite wages and light chips. Part of P5 vertical argument around vert:prices. At this seam:

* Tenancy provides placements. In particular, given Mint weights on
  X and Y with controlled gap, get one placement, with invoices.
* The beacon policy at that placement gives an actual paired score
  (bivariate polynomials predicting bills on both sides)
  across apertures. It reads at every positive rational aperture
  (note required clearance in width for X), but only on **some**
  choices; and its balance estimate is still just through aperture
  one. Use comparison to keep the same pay.
* Water through mask theory. Here checking the auditor hypothesis
  includes checking fee vanishing on zero-mass pieces.
* With ignition from gates we now have Green for sound knapsacks
  (using a thick mask witness, i.e., a mask of positive mass
  within the allowed offsets). Using this, earn seasonal certificates
  for X-side wages (bank weight, thick mask). These record in
  particular: bill of output after T (when available), along a width
  line at label zero, is polynomial in aperture with specified value
  at zero (charge of input). Here bill uses the rate factor; we work
  with real projections.
* To get visibility for a chip, again use beacon policy (appropriate
  placement). Now use those certificates at the ascended knapsack;
  this supplies a premise of `Policy.glow`. Thus light it upstairs.
* Like `TerminalAuth`, `CargoAuth` now
  concerns stations with the **stronger** Standing hypothesis.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands

set_option autoImplicit false
open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open Iris DG Supply PIT Cache Sweep Probe Emission
open BoxOffice Beacon
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}] [MintLaw] [RoofLaw] [PricingAPI]

variable [LocalCore C] [SemTensor C] [TailTensor C] {B : BoxOffice.Board}
  {a : Persona b y} {D : Domain S.clock}
  {o : Thermo a.twin} {r : b.Streets}

variable (h : a.OpenTill (Iris.broadcast S B.c) D o r) {k : Knapsack}
include h

open Mizzle Banco
variable {N : Set (Offset S.n F)}

section
variable [AuditorLaw]

/-- Pay for mask refinement using the audit result. -/
lemma OpenTill.watered
    (ok : k.Sound) (signed : a.Performer B) (t : ℚ) :
    Watered N (o.pack k (b.crew r) U a.m a.grant) t := by
  have ml (Ω : Worth.Mask S) : Worth.mass Ω Ω = liters Ω := by
    unfold Worth.mass liters
    rw [inf_idem]
  refine Banco.watered (p := b.run.buttons) (s := fun _ => S.clock.totalDim)
    ok.toFits.cfg ?_ (fun _ _ _ _ _ _ => rfl) ?_
  · intro u hu Ω thick
    let τ : Mountain.Task (Worth.Mask S) := ⟨u, t, Ω⟩
    have pτ := (τ.sold_iff.mpr ⟨hu, thick⟩).1
    refine ⟨h.charter τ pτ, h.access pτ k ok, Cuisine.Quest.fee a.site u,
      (signed.shines u).good_on ?_, ?_⟩
    · intro ℓ white wide
      -- Fee analysis applies in snowy range; the thermometric strait is inside.
      have w := h.weathered
      refine Cuisine.Quest.snow_of_clear w.playing.good w.clear hu.1 white ?_ ?_
      · have e : (o.strait u).left.hub = a.site.i :=
          (w.ready.hub_left u).trans (congrArg Subtype.val w.i)
        rw [← e]
        exact wide.2.1.le
      · have e : (o.strait u).right.hub = a.site.j :=
          (w.ready.hub_right u).trans (congrArg Subtype.val w.j)
        rw [← e]
        exact wide.2.2.le
    · intro ℓ _ ω _ nil
      rw [Cuisine.Quest.fee, ml, nil, zero_mul]
  · intro u _
    let c := S.clock.kappa 0 a.site.s.w
    let e := (u : ℝ) ^ S.clock.totalDim
    refine ⟨(c * e)⁻¹, fun Ω _ => ?_⟩
    change (Worth.mass Ω Ω * c * e)⁻¹ = _
    rw [ml, mul_assoc, mul_inv]

end

variable [Beacon.PolicyLaw] [HaveLocale] [CharterLaw]

open MGL
section
variable {wx : Award (b.crew r) U a.m a.twin.fx l.Weight}
  {wy : Award (b.crew r) U a.m a.twin.fy l.Weight}
  {H : Mandate.Head a.site} {cost : Peak.Budget} {toll : ℝ}

/-- Read paired scores. The *single* cost from the lease,
not a separate choice at each mask or weight. -/
lemma OpenTill.measuredOn [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    (ok : k.Sound) (act : a.Performer B)
    (lease : a.Runs B D o r wx wy H cost)
    (lx : Levy o.X l.bank toll wx) (ly : Levy o.Y l.bank toll wy) :
    (a.manifest o r k wx wy).MeasuredOn N := by
  intro t v
  refine ⟨_, cost.margin_nonneg (2 * S.clock.totalDim), ?_⟩
  intro Ω thick u w mu mw δ nn gap
  have pos : 0 < Worth.mass Ω Ω := by
    unfold Worth.mass
    rw [inf_idem]
    exact thick.1
  obtain ⟨_, _, post, px, py, accepted, fx, fy⟩ :=
    lease.award pos mu mw nn gap
  have cover := PolicyLaw.issue r post (px := px) (py := py)
    h.toStanding act h.coverage pos accepted
  obtain ⟨inp, score, fare, okKey, paid, prices⟩ :=
    cover.prices k ok (fx k.X ok.x) (fy k.Y ok.y) t v
  refine ⟨_, inp, score, okKey, le_rfl, fare, paid, ?_, ?_⟩
  · rintro q j _ ⟨pq, f, hf, rfl⟩
    let τ : Mountain.Task (Worth.Mask S) := ⟨q, t, Ω⟩
    have high : o.High τ (t + j) := ((o.mem_T_iff _ _ τ).mp hf).1
    obtain ⟨g, hg, fee⟩ := (prices q pq).X j high
    exact Eq.trans (congrArg (_ • ·) (h.agreeX ok lx τ pq pos t rfl hf hg mu.bank v)) fee
  · rintro q j _ ⟨pq, f, hf, rfl⟩
    let τ : Mountain.Task (Worth.Mask S) := ⟨q, t, Ω⟩
    obtain ⟨g, hg, fee⟩ := (prices q pq).Y j
    exact Eq.trans (congrArg (_ • ·) (h.agreeY ok ly τ pq pos hf hg mw.bank v)) fee

omit h [PolicyLaw] [CharterLaw] [LocalCore C] [SemTensor C] [TailTensor C]
  [RoofLaw] [PricingAPI] [HaveLocale] in
private lemma seasonal_of_green {Ω : Worth.Mask S} {w : l.Weight}
    (green : ((a.manifest o r k wx wy).field 0).Green N)
    (thick : Thick N Ω) (bank : l.Bank w)
    (spin : (o.dialX (a.perch r k)).Spins o.d)
    (bound : ((o.dialX (a.perch r k)).price UpperHalfPlane.I).BddCharge (wx k.X w)) :
    Seasonal a o r Ω k (wx k.X w) := by
  refine ⟨spin, bound, ?_⟩
  intro v π c
  obtain ⟨p, deg, base, bill⟩ := green.X v Ω w thick bank c π
  refine ⟨p, deg, base, ?_⟩
  intro q pos τ t mem
  refine (bill ⟨_, ⟨pos, t, ?_, rfl⟩, π.map_smul ..⟩).symm
  change t ∈ (o.gift (a.perch r k) (a.grant τ) τ).T (0 + c * q)
  rw [zero_add]
  exact mem

/-- Given the seasonal certificates, the policy can see a chip. It may use additional
layout roles available on ascent; then use flash propagation.
Also check meter exponent is within the summer grid bound. -/
lemma OpenTill.lease_flashes [EnlargeLaw] [BareLaw]
    (ok : k.Sound) (rich : k.Rich) (act : a.Performer B)
    (lease : a.Runs B D o r wx wy H cost)
    (lx : Levy o.X l.bank toll wx)
    (seasons : ∀ j : Knapsack, j.Sound → ∀ Ω : Worth.Mask S, Thick N Ω →
      ∀ w, l.Bank w → Seasonal a o r Ω j (wx j.X w))
    {A : Set (AutoSpace S.n F)}
    (comp : IsCompact (closure A))
    (clear : ∀ Ω : Worth.Mask S, 0 < Worth.mass Ω Ω → ↑Ω ⊆ N → Gold.Clear l A Ω) :
    (a.manifest o r k wx wy).Flashes A N := by
  apply h.flashes ok rich lx
  rintro m pass W sub chip ⟨q, label, Ω⟩ sold eq v high
  change label = 0 at eq
  subst label
  have thick := ((Task.sold_iff _).mp sold).2
  obtain ⟨⟨pq, pos⟩, offsets⟩ := sold
  have season := seasons _ pass.ascend _ thick _ (FieldSetup.Scope.chip_bank chip)
  obtain ⟨_, _, post, px, py, _, accepted, cert, slip⟩ :=
    lease.light chip pos comp (clear _ pos offsets) sub
  have cover := PolicyLaw.issue r post (px := px) (py := py)
    h.toStanding act h.coverage pos accepted
  have gp : 0 < S.summerGrid.g := by
    rw [S.summerGrid_g]
    exact lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨f, mem, _, _, lit⟩ :=
    cover.glow k m q v _ pass gp (o.card.le_summerGrid_g D) cert
      (slip _ pass.ascend.x) pq high season
  exact ⟨f, mem, _, 0.435, by norm_num, lit⟩

end

open Wall AG AG.Space
variable
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
    [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
    [TileOrientation p l.ground.k S.n S.Emb]
    [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    [KiteAPI] [PinionAPI] [Price.Brody] [EnlargeLaw] [BareLaw]
    [CareerLaw] [LeaseLaw] [AuditorLaw] [WaterAPI] [SpritzerAPI]

omit h

theorem cargoAuth_of_mail {H} (m : x.Mail H B)
    (pos : 0 < S.clock.totalDim) (cover : (Iris.broadcast S B.c).Coverage)
    (service : x.Smeltery H (Iris.broadcast S B.c)) :
    x.CargoAuth H B := by
  intro I U y b eq a D o st r A N toll wx wy voucher
  subst H
  have act := st.weathered.playing.performer m st.weathered.ci
  have paid := act.openTill (r := r) st pos cover service
  obtain ⟨_, _, lease⟩ := LeaseLaw.lets act.toOpening st.weathered voucher.tenancy
  have lx := voucher.left
  have ly := voucher.right
  have ready (k : Knapsack) (ok : k.Sound) :=
    paid.green (N := N) ok lx ly (paid.measuredOn ok act lease lx ly) (paid.watered ok act)
  have seasons (k : Knapsack) (ok : k.Sound) (Ω : Worth.Mask S) (thick : Thick N Ω)
      (w : l.Weight) (bank : l.Bank w) : Seasonal a o r Ω k (wx k.X w) := by
    obtain ⟨green, spin, bound⟩ := ready k ok Ω thick
    exact seasonal_of_green (green 0) thick bank spin (bound w bank)
  refine ⟨lx, ly, fun k ok rich => ⟨lx.allowance _ ok.x, ly.allowance _ ok.y, ?_⟩⟩
  have light := paid.lease_flashes ok rich act lease lx seasons voucher.compact voucher.clear
  exact (a.manifest o r k wx wy).profit (fun Ω h => (ready k ok Ω h).1) light Complex.reLm

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
