module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Visor
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Overture
import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Roast
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Auth.Shallow

/-!
# Era activation

Given Dreamland (every static Shore has a Gleam and a Bed),
combine Era Persona activation receipts (`Visor`)
with Year invoice arrival (`Arrival`).

* `Dreamland.bought` is available for the year-upgrade, before crowning;
* `Shore.song` is available after crowning; shows the effective Shore Recipe
  plays.
* caller invokes the year-upgrade and arranges crowning
  (bridges `Paid` to `Invests`, arranges geography credentials, and
  activates).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Oasis Supply Stereo Author Lander Anchor Almanac Ministry PIT Cuisine.Tide Filter
open scoped Ac _root_.Topology

theorem saleW_turn {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
    [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
    {I : Type} {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    (P : Placard o b T s) (W : I → ℝ) (r : l.RootDay a) (d) :
    (Multi.change r P).saleW W (Multi.turn r d) = P.saleW W d := by
  unfold Placard.saleW
  rw [Multi.sale_change]

private lemma all_reads {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
    [GenericKit.{0}] [Serre.Available.{0}] {o : Outpost B}
    {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
    {I : Type} {U : UFrame I} {T : I → Terrain l (fun _ => a)} {x y : I → Sigils}
    {z : Stereo.Actual s o I} {W : I → ℝ} {f : z.Films W}
    {P : Placard o b T (z.parcels x y)} {μ m} {k}
    {R : Set (l.RootDay a)}
    (one : f.Reads U P μ m k) (pos : 0 < m)
    (all : ∀ r ∈ R, f.Reads U
      (Multi.change r P) μ m k) :
    Static R U P μ W := by
  classical
  intro Ω D d n gd ε e
  choose u a using fun Ω => (z.table U).surjective one.primed.rate.ok (k Ω)
  have c := one.covers a
  have t := c.well.span (fun i : ↥n => P.saleW W (d i)) (k := u Ω) (fun i => by
    obtain ⟨r,m,h⟩ := Multi.good_iff.mp (gd i i.property)
    rw [← saleW_turn P W r]
    exact ((all r m).covers a).test Ω _ h) n.attach
  filter_upwards [(c.well.gross pos t (c.gross Ω)).ev (lt_add_of_pos_right _ e)] with i hi
  unfold spend
  rw [← n.attach_image_val, Finset.sup_image]
  exact hi.le

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  {a : S.QuakeShape} {I : Type} {U : UFrame I}
  (D : Daylight S) (g : Dial l a)

@[expose] section

variable [Serre.Available.{0}]

structure Stock : Prop where
  auth : h.tape.Auth H
  licenses : ∃ P dim, h.tape.Licenses H P dim

variable {h D g}

namespace Shore

variable (x : Shore h D g U)

lemma ready (s : Stock h) : Visor.Ready x.persona g.b where
  play := x.play
  fleet := x.fleet
  actor := s.auth.ready
  licenses := s.licenses
  roast := @roasts _ _ _ _ _ _ _ _ _ _ m.R.starTensor m.R.windowTensor
  pair := ⟨x.play.good.sane.ordinary,x.play.good.sane.native,rfl,rfl,rfl⟩

lemma present (s : Stock h) (f : x.Gleam) {k c} (b : x.Buyer k)
    (r : x.Rate k c) : Visor.Present x.persona k g.b c := by
  obtain ⟨_,p,q⟩ := f.lights k b
  cases tendsto_nhds_unique r p
  exact ⟨x.ready s,b.2.focal,f.passport _ (x.adm b),q⟩

end Shore

omit [Serre.Available]

lemma Stock.shore (s : Stock h) {x : Well l a U (m.script S)}
    (w : x.Licensed D h.plate.ask g) (same : x.T = fun _ => x.t)
    {W : ℝ} (one : 1 ≤ W) :
    ∃ y : Shore h D g U, y.well = x ∧ y.b.W = W := by
  obtain ⟨d,T,t,r⟩ := x
  change T = (fun _ => t) at same
  subst T
  let := pass_ci w.pass
  obtain ⟨z,hz⟩ := UFrame.CI.exists_tendsto U
  let e (i) := max W (z i : ℝ)
  have high (i) : W ≤ e i := le_max_left ..
  have deep : Tendsto e U.f atTop :=
    tendsto_atTop_mono (fun i => le_max_right ..) (tendsto_natCast_atTop_atTop.comp hz)
  let a : Shooting h.tape U (fun _ => a) :=
    ⟨d,r,fun _ => t,W,e,fun i => some (d.tray i)⟩
  obtain ⟨f,u,_,rows⟩ := w.pass.under
  have booked : a.Booked f :=
    ⟨u,w.ok,rows _ (u.valid.first_mem u.nonempty),one_pos.trans_le one,high,deep,fun _ => rfl⟩
  obtain ⟨_,_,l⟩ := s.licenses
  have bLit : (background h.plate W e).Lit := (l.wages booked).ground.lit
  exact ⟨⟨t,d,r,w,⟨H,W,e,bLit⟩,rfl,one,high,deep⟩,rfl,rfl⟩

lemma Stock.obey [Theme.GrowLaw] (s : Stock h) : Obey D h.plate.ask g := by
  intro I U d T t w
  obtain ⟨f,u,_,r⟩ := w.under
  obtain ⟨m,h,_⟩ := Theme.GrowLaw.extend (A := h.plate.film.patch T)
    u.valid u.nonempty (s.auth.can u r) ∅ (by simp) (by simp)
  exact ⟨m,h⟩

end

@[expose] section

variable [Serre.Available.{0}]

namespace Shore
variable {h D g} (x : Shore h D g U)

abbrev fee (k : Sticker I) := g.price x.t k.fare

def Bed (K : x.cv.Draft) : Prop :=
  ∀ k c, x.Buyer k → x.Rate k c →
    ∃ R, Visor.Sleep x.persona k g.b c (x.fee k.toSticker) (K.k k) R

abbrev Coronated :=
  ∀ k, x.openFor k → (x.plan k).Crown U g.n (x.fee k)

abbrev Shows :=
  x.cv.Shows (fun _ => x.t) g.b x.film g.High (g.price x.t)

end Shore

structure Dreamland : Prop where
  stock : Stock h
  lights {I : Type} {U : UFrame I} (x : Shore h D g U) : x.Gleam
  bed {I : Type} {U : UFrame I} (x : Shore h D g U) : ∃ K, x.Bed K

variable {h D g} [Custodian.PrintingKit] [Dust.ChartKit]

namespace Shore
variable {x : Shore h D g U} (s' : Stock h) (v : x.Gleam)
    {K : x.cv.Draft} (bed : x.Bed K)
include s' v bed

lemma deploy (k) (a : x.openFor k) :
    (x.plan k).Deploys U (x.fee k) (fun _ => x.b.W) := by
  obtain ⟨Y,c,p,b,r⟩ := v.loads k a
  obtain ⟨R,e⟩ := bed _ _ b r
  exact (x.present s' v b r).deploy e p

omit s' v bed [Custodian.PrintingKit] [Dust.ChartKit] in
private lemma rehung {k c} (t : Visor.Present x.persona k g.b c)
    (a : x.openFor k.toSticker) {roots} (parade : Parade h D g roots)
    {q} (hq : q ∈ roots) :
    Visor.Present x.persona k (g.b.withRoot q) c where
  setup := { t.setup with pair :=
    ⟨t.setup.pair.ordinary,t.setup.pair.native,rfl,rfl,rfl⟩ }
  focus := t.focus
  passes := parade x k.toSticker a q hq
  meter := t.meter

omit s' v bed in
private lemma replay {k c R} (q : l.RootDay _)
    (t : Visor.Present x.persona k (g.b.withRoot q) c)
    (e : Visor.Sleep x.persona k g.b c (x.fee k.toSticker) (K.k k) R) :
    (Visor.negatives x.persona k).Reads U (Multi.change q (x.plan k.toSticker))
      (x.fee k.toSticker) c R := by
  rw [← x.reprint _ q]
  exact t.raw (R := R) e.trace (revenue_gap e.limit)

lemma many (k) (a : x.openFor k)
    {roots} (parade : Parade h D g roots) :
    Static roots U (x.plan k) (x.fee k) (fun _ => x.b.W) := by
  obtain ⟨Y,c,p,b,r⟩ := v.loads k a
  obtain ⟨R,e⟩ := bed _ _ b r
  have t := x.present s' v b r
  refine all_reads (z := Visor.z x.persona ⟨k,Y⟩) (W := fun _ => x.b.W)
    (f := Visor.negatives x.persona ⟨k,Y⟩) (P := x.plan k) (t.dream e) p ?_
  intro q hq
  exact replay (K := K) (k := ⟨k,Y⟩) q (rehung t a parade hq) e

theorem song (cr : x.Coronated) : x.Shows K := by
  let := x.ci
  intro k a f
  have b : x.Buyer k := ⟨a,f⟩
  obtain ⟨c,r,_⟩ := v.lights k b
  obtain ⟨_,e⟩ := bed k c b r
  refine ⟨c,(x.present s' v b r).awake e (deploy s' v bed _ (x.adm b)) ?_⟩
  exact (cr _ (x.adm b)).width _ ⟨_,one_pos,.of_forall fun _ => x.w⟩

end Shore

theorem Dreamland.bought (p : Dreamland h D g)
    {roots} (parade : Parade h D g roots) :
    Bought m.outpost D h.plate.ask g roots := by
  intro I U y lic same k a W one
  obtain ⟨x,rfl,rfl⟩ := p.stock.shore lic same one
  obtain ⟨K,bed⟩ := p.bed x
  exact Shore.many p.stock (p.lights x) bed k a parade

theorem Dreamland.arrived [Theme.GrowLaw] (p : Dreamland h D g)
    {roots} (parade : Parade h D g roots)
    (year : AnnualPass D g)
    {L} (stair : Stair m.outpost D h.plate.ask g roots L)
    {x : Well l a U (m.script S)} (w : x.Licensed D h.plate.ask g)
    (k : Sticker I) (a : Admit g x k) :
    Multi.Paid roots L U (book m.outpost g x k) (g.price x.t k.fare) :=
  arrival year p.stock.obey (p.bought parade) stair w k a

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
