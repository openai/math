module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Calibration
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Snow
public import OAI.NumberTheory.Langlands.Revenue
import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Readings

/-!
# The Era viewer

A playing Persona defines a Career over a static terrain.
`Trace` requests a raw kernel coefficient that is below every
bare test of a link cell at depth `D`. Later this comes from
the raw receipt law of the Persona.

Theorem `Present.exercise`: using the trace guarantee, test each coupon
at just one link depth. From a split deployment, effective Era kernels
likewise pass (`Present.awake`). `Sleep` expresses the trace guarantee
and calibrated Revenue predicates for the two kernels.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Filter OrderDual
open scoped Ac _root_.Topology

section
variable {M : Type*} [GeneralizedBooleanAlgebra M] {μ : M → ℝ}
    {C : Ac} [Abel C] [Measured C] {V : C} {K R : M → Sb V}

lemma partition_sum (h : Revenue K μ) (Ω : M) (p : Finpartition Ω) :
    p.parts.inf K = K Ω :=
  ((revenue_iff h.mass).mp h).1.split Ω p

lemma recover [LengthComplete C] (h : Revenue K μ) (r : MaskBound R μ) (le : R ≤ K)
    (Ω : M) :
    Tendsto (fun p : Finpartition Ω => gap (K Ω) (p.parts.inf R)) atBot (𝓝 0) := by
  obtain ⟨s,g⟩ := (revenue_iff h.mass).mp h
  have eq : (⨆ p : Finpartition Ω, p.parts.inf R) = K Ω :=
    congrFun (s.shed_eq g (x := toDual ∘ R) le
      (by simpa only [Function.comp_apply, rk_flip] using r.bound)) Ω
  have := RankMetric.supConvergenceClass (Sb V)
  have lim : Tendsto (fun p : Finpartition Ω => p.parts.inf R) atBot (𝓝 (K Ω)) := by
    rw [← eq]
    apply tendsto_atBot_ciSup
    · intro p q hpq
      refine Finset.le_inf (fun x hx => ?_)
      obtain ⟨y,hy,hxy⟩ := hpq hx
      exact (Finset.inf_le hy).trans (r.anti hxy)
    · exact OrderTop.bddAbove _
  simpa only [Function.comp_def, gap_self] using
    continuous_gap.tendsto (K Ω,K Ω) |>.comp (tendsto_const_nhds.prodMk_nhds lim)

lemma revenue_gap (h : MaskBound K μ) (Ω : M) : gap ⊤ (K Ω) ≤ μ Ω := by
  refine le_trans (le_of_eq ?_) (h.bound Ω)
  rw [gap, top_inf_eq, sub_eq_iff_eq_add', Sb.rk_top, Sb.rk_eq, Length.sb_add_quot]

end

open Supply Stereo Author Lander Anchor Almanac Ministry PIT Cuisine.Tide Filter
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S} {s : g.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  {a : S.QuakeShape} {I : Type} {U : UFrame I} {b : Album h.tape U}
  (r : Persona b (fun _ => a))

@[expose] section

variable [Serre.Available.{0}]
namespace Visor

variable {h}

abbrev panel : Still h.tape U r.site.t :=
  ⟨r.d,r.m,b.W,b.e,r.snap.flap⟩

/-- Licenses arranges earnings in all episodes, but geometric activation and
the gate for a particular buyer are separate inputs. -/
structure Ready (n : Banner l a) : Prop where
  play : r.Playing
  fleet : b.H = H
  actor : h.plate.actor.Ready
  licenses : ∃ P dim, h.tape.Licenses H P dim
  roast : Roasts m.outpost l
  pair : Parallel r.site.s n

variable (k : Buoy I B.N.op)

abbrev Result := ((z r k).table U).Result

abbrev link (Ω : Plaque S) (j D : ℝ) (i : I) : Smear (z r k i).shot (slide h b.W (b.e i)) :=
  linkCell (o := m.outpost) (panel r) b.H r.stay Ω j D i

abbrev Bare :=
  ∀ i, Sb ((z r k i).shot.eval (z r k i).shot.wheel)

abbrev test (q : Bare r k) : (z r k).Domain := fun i => (z r k i).shot.toss (q i)

abbrev vote := ((z r k).table U).vote

def Peeps (Ω : Plaque S) (j D : ℝ) (q : Bare r k) : Prop :=
  ∀ i, (r.shade i).Reduces
    ((slide h b.W (b.e i)).showCut (feesight (link r k Ω j D i))) (q i)

def Trace (j : ℝ) (R : Plaque S → Result r k) : Prop :=
  ∀ Ω D, 0 < D →
    ∀ q, Peeps r k Ω j D q → R Ω ≤ vote r k (test r k q)

structure Present (n : Banner l a) (c : ℝ) : Prop where
  setup : Ready r n
  focus : k.toSticker.Focal (cv r).st
  passes : Passport (plan r n k.toSticker) r.d k.toSticker
  meter : Meter r k c

end Visor

end

namespace Visor
namespace Present

variable [Serre.Available.{0}] {h r} {k : Buoy I B.N.op} {n : Banner l a} {c : ℝ}
  (u : Present r k n c)

include u

open Custodian

private lemma page : PlainPage (cv r).st k.bag :=
  PlainPage.ofOrd u.focus.toOrdMark

lemma safe : ∀ᶠ i in U.f, SafeShot (z r k i).shot := by
  obtain ⟨_,t,_⟩ := u.setup.play.clear
  have snd := u.setup.play.ok.sound t.booked.under.valid
  filter_upwards [snd, u.page.valid, u.page.plain] with i s v p
  exact ⟨u.setup.actor, s, v, p⟩

lemma sound (i : I) : (r.shade i).Sound := by
  obtain ⟨_,t,_⟩ := u.setup.play.clear
  obtain ⟨_,_,x⟩ := u.setup.licenses
  exact r.shade_sound (x.wages t.booked).ground i

lemma w : 0 < b.W := one_pos.trans_le u.setup.play.w

variable {Ω : Plaque S} {D : ℝ}
  {d : n.Plaint (venues (backdrop r))}

private lemma gate : Gate (panel r) (fun i => (k.bag i).pay) (plan r n k.toSticker) :=
  u.passes

private lemma signal [PrintingKit] (gd : d.Good U Ω) (pos : 0 < D)
    (cmp : b.W < (n.j - d.q.1 - d.q.2) * D) :
    Tendsto (fun i => snow (plan r n k.toSticker) d (panel r) b.H r.stay Ω D i
      (z r k i).base) U.f (𝓝 0) := by
  simp only [u.setup.fleet]
  obtain ⟨f,t,_⟩ := u.setup.play.clear
  obtain ⟨P,Dm,x⟩ := u.setup.licenses
  have bk : (panel r).shot.Booked f := t.booked
  have wg : (panel r).shot.Wages H P Dm f := x.wages bk
  have fk : Flake (o := m.outpost) (panel r) (fun i => (k.bag i).pay) :=
    flake_pay (o := m.outpost) (g := r.site.F) wg u.page
  have lim := snow_limit (o := m.outpost) (l := l) (a := panel r) (H := H)
    (A := fun i => (k.bag i).pay) (L := P) (dim := Dm) (f := f)
    (Q := plan r n k.toSticker) (d := d) (Ω := Ω)
    u.setup.roast h.income h.gears.symm r.stay u.setup.pair
    bk t.fits wg.toEarnings fk u.gate gd pos cmp
  refine lim.congr' ?_
  exact u.page.plain.mono fun i p =>
    congrArg (snow (plan r n k.toSticker) d (panel r) H r.stay Ω D i)
      (p.base (r.m i).tray).symm

private lemma snow_eq (i) :
    snow (plan r n k.toSticker) d (panel r) b.H r.stay Ω D i (z r k i).base =
      frost (h.tape.spark (r.m i) (b.e i)) r.site.t (H.ore S) (z r k i).base
        ((plan r n k.toSticker).sale d i) b.W
        (link r k Ω n.j D i (z r k i).base) := by
  refine congrArg₂ (fun f y => frost (h.tape.spark (r.m i) (b.e i)) r.site.t
    f (z r k i).base y b.W (link r k Ω n.j D i (z r k i).base))
    (congrArg (fun x : Fleet B.rates p => x.ore S) u.setup.fleet)
    (changeWord_self (m.outpost.Cuts S) _ ((plan r n k.toSticker).sale d i))

lemma beam [PrintingKit] [Dust.ChartKit] (gd : d.Good U Ω) (pos : 0 < D)
    (cmp : b.W < (n.j - d.q.1 - d.q.2) * D)
    {q : Bare r k} (read : Peeps r k Ω n.j D q) :
    Tendsto (fun i => (negatives r k i).camera.miss (test r k q i)
      ((plan r n k.toSticker).saleW (fun _ => b.W) d i)) U.f (𝓝 0) := by
  have rt := u.meter.rate.rate
  have limit := (u.signal gd pos cmp).mul (rt.div_const b.W)
  rw [zero_mul] at limit
  refine squeeze_zero' (.of_forall fun _ => Camera.miss_nn ..) ?_ limit
  filter_upwards [u.safe, u.meter.rate.on, u.meter.rate.pos] with i s on up
  rw [u.snow_eq i]
  exact calibration h (r.m i) (k.bag i) (k.aux i) r.site.t (u.sound i) u.w
    (u.setup.play.high i) on s up (link r k Ω n.j D i) (read i)
    ((plan r n k.toSticker).sale d i)

lemma peep (j D : ℝ) (Ω : Plaque S) : ∃ q, Peeps r k Ω j D q := by
  choose q e using fun i => exists_red (u.sound i)
    ((slide h b.W (b.e i)).showCut (feesight (link r k Ω j D i)))
  exact ⟨q,e⟩

private lemma depth (gd : d.Good U Ω) :
    ∃ D, 0 < D ∧ b.W < (n.j - d.q.1 - d.q.2) * D := by
  have p := gd.fits.2.2
  have v : (0 : ℝ) < n.j - d.q.1 - d.q.2 := by linarith
  obtain ⟨D,h⟩ := exists_gt (b.W / (n.j - d.q.1 - d.q.2))
  exact ⟨D,(div_pos u.w v).trans h,(div_lt_iff₀' v).mp h⟩

lemma exercise [PrintingKit] [Dust.ChartKit]
    {R : Plaque S → Result r k} (tr : Trace r k n.j R)
    (gd : d.Good U Ω)
    (x : (z r k).Domain) (e : vote r k x ≤ R Ω) :
    Tendsto (fun i => (negatives r k i).camera.miss (x i)
      ((plan r n k.toSticker).saleW (fun _ => b.W) d i)) U.f (𝓝 0) := by
  obtain ⟨D,p,w⟩ := u.depth gd
  obtain ⟨q,t⟩ := u.peep n.j D Ω
  have y := tr Ω D p q t
  have v := (Table.merit ((z r k).table U) u.meter.rate.ok x (test r k q)).add
    (u.beam gd p w t)
  have ey : gap (vote r k x) (vote r k (test r k q)) = 0 :=
    gap_eq_zero.mpr (e.trans y)
  change Tendsto _ U.f (𝓝 (gap (vote r k x) (vote r k (test r k q)) + 0)) at v
  rw [ey, add_zero] at v
  exact squeeze_zero (fun _ => Camera.miss_nn ..) (fun _ => Camera.regret ..) v

lemma raw [PrintingKit] [Dust.ChartKit]
    {R : Plaque S → Result r k} (tr : Trace r k n.j R)
    {μ : ℝ} (price : ∀ Ω, gap ⊤ (R Ω) ≤ budget μ Ω * c) :
    (negatives r k).Reads U (plan r n k.toSticker) μ c R where
  primed := u.meter
  gross := price
  test Ω _ g := by
    obtain ⟨x,e⟩ := Table.surjective _ u.meter.rate.ok (R Ω)
    exact ⟨x,e,u.exercise tr g x e.le⟩

end Present
end Visor

namespace Visor

variable [Serre.Available.{0}] {h} (k : Buoy I B.N.op)

structure Sleep (n : Banner l a) (c μ : ℝ) (K R : Plaque S → Result r k) : Prop where
  invoice : Revenue K (fun Ω => budget μ Ω * c)
  under : R ≤ K
  limit : MaskBound R (fun Ω => budget μ Ω * c)
  trace : Trace r k n.j R

variable [Custodian.PrintingKit] [Dust.ChartKit]
  {r k} {n : Banner l a} {c μ : ℝ} {K R : Plaque S → Result r k}

namespace Present

variable (u : Present r k n c) (sl : Sleep r k n c μ K R)
include u sl

lemma dream : (negatives r k).Reads U (plan r n k.toSticker) μ c R :=
  u.raw sl.trace (revenue_gap sl.limit)

lemma deploy (pos : 0 < c) :
    (plan r n k.toSticker).Deploys U μ (fun _ => b.W) :=
  (u.dream sl).deploys pos

lemma awake [U.CI] (d : (plan r n k.toSticker).Deploys U μ (fun _ => b.W))
    (sp : Mask.Split ((plan r n k.toSticker).giftW U (fun _ => b.W)) (budget μ)) :
    (negatives r k).Plays U (plan r n k.toSticker) μ c K where
  primed := u.meter
  gross := revenue_gap sl.invoice.toMaskBound
  test Ω _ gd := by
    have ok := u.meter.rate.ok
    let t := (z r k).table U
    obtain ⟨x,v⟩ := t.surjective ok (K Ω)
    refine ⟨x,v,Cost.tendsto ?_ (.of_forall fun _ => Camera.miss_nn ..)⟩
    let sh := (cv r).note n.x n.z k.toSticker
    refine miss_effective (U := U) (s := sh)
      (c := (negatives r k).cameras)
      (u.meter.well (fun i => (sh i).x) (fun i => (sh i).y)) d sp
      t.vote (t.surjective ok) (t.merit ok) R
      (fun _ _ e _ g => Cost.of_tendsto (u.exercise sl.trace g _ e)) (k := x) ?_ gd
    rw [v]
    exact recover sl.invoice sl.limit sl.under Ω
  split Ω p := (partition_sum sl.invoice Ω p).symm

end Present

end Visor

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
