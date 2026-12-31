module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Income

/-!
# Link capture in static years

Through the episodes a sticker's badge word is fixed (`A`); registration
recognizes each Era coupon as a printer coupon. Thus it is absorbed by
the width-W test at large fixed depth D. Here take the limit along the
Era in raw gap currency, on the ordinary wire plate in the physical spark.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Lander Ministry Almanac Supply Custodian Anchor Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {q : S.QuakeShape} {b : Banner l q}
  {I : Type} {U : UFrame I}

structure Parallel {p : Nat.Primes} {l : S.Scope p} (s : Spire l) (b : Banner l q) : Prop where
  ordinary : q.Ordinary
  native : b.Native
  x : s.x = b.x
  y : s.y = b.z
  w : s.w = b.w

/-- Authority, specialized application of Grill. -/
structure Roasts (o : Outpost B) (l : S.Scope o.p) : Prop where
  cooks {q : S.QuakeShape} {b : Banner l q} {s : Spire l} {I : Type} {V : UFrame I} [V.CI]
      {t : Terrain l (fun _ => q)} {m : I → Shipment} {r : Route I}
      {Q : Placard o b (fun _ => t) m} {d : b.Plaint (venues (fun _ : I => t))}
      {Ω : Plaque S} {D W : ℝ} :
    Parallel s b → Q.Registered V r t →
    (r.cap o (fun _ => t) t r.A).Valid V →
    d.Good V Ω → 0 < D → 0 < W →
    W < (b.j - d.q.1 - d.q.2) * D →
    Test (c := r.cap o (fun _ => t) t r.A) s V
      (fun i => redirect o S (r.shipment i).w (Q.sale d i)) Ω b.j D W

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  {t : Terrain l (fun _ => q)}
  {x : Tape P o.vox} {a : Still x U t} {H : Fleet B.rates o.p}
  {s : Spire l} {m : I → Shipment}
  {Q : Placard o b (fun _ => t) m}
  {d : b.Plaint (venues (fun _ : I => t))} {Ω : Plaque S} {A : I → Badges}

/-- Badge word frozen through episodes. -/
structure Flake (a : Still x U t) (A : I → Badges) : Prop where
  frozen : a.shot.epoch.Frozen A
  sub : ∀ᶠ i in U.f, A i ⊆ a.shot.mask i

def Gate (a : Still x U t) (A : I → Badges)
    (Q : Placard o b (fun _ => t) m) :=
  ∀ᶠ i in U.f, ∃ X Y, Q.Registered (a.shot.year i) ⟨X,Y,A i,a.shot.z⟩ t

omit [Serre.Available] in
lemma flake_pay [PrintingKit] {f g : Face} {L : Legend.Patch l} {dim}
    (wages : a.shot.Wages H L dim f) {A : I → Tokens}
    (page : PlainPage (a.shot.station g) A) : Flake a (fun i => (A i).pay) :=
  let ok := (PrintingKit.claims (wages.printing g)).page page
  ⟨ok.mono fun _ h => h.2.paid, ok.mono fun _ h => h.1.subset⟩

def linkCell (a : Still x U t) (H : Fleet B.rates o.p)
    (v : s.Stays t.venue) (Ω : Plaque S) (j D : ℝ) (i : I) (A : Badges) :=
  (a.both H v).sticker (a.shot.year i) A (Worth.link s Ω j D) i

section
variable (Q : Placard o b (fun _ => t) m)
  (d : b.Plaint (venues (fun _ : I => t)))

/-- Frost in one year's Spark. `E` will be the raw pair-site sticker cell. -/
def drift (H : Fleet B.rates o.p)
    {g : Mirror.Gear} {b : Book g.N Badge} {z : Badge → ℕ}
    (k : Spark S o.vox z g b) (W : ℝ) (i : I) (A : Badges) (E : g.c.Cut (b.v A)) : ℝ :=
  frost k t (H.ore S) A (redirect o S (A.withZoom z) (Q.sale d i)) W E

abbrev snow (a : Still x U t) (H : Fleet B.rates o.p)
    (v : s.Stays t.venue) (Ω : Plaque S) (D : ℝ) (i : I) (A : Badges) : ℝ :=
  drift Q d H (x.spark (a.m i) (a.e i)) a.W i A (linkCell a H v Ω b.j D i A)

end

variable {f : Face} {L : Legend.Patch l} {dim : Finset ℕ → ℝ → ℝ}
  {D : ℝ} {i : I}

omit [Serre.Available] in
private lemma linkCell_static (v : s.Stays t.venue)
    {A : Badges} (slots : A.slots = s.slots) (j : ℝ) :
    linkCell a H v Ω j D i A =
      (vault a.shot.series t (H.ore S) v slots (a.shot.year i)).sticker (holders a.shot.h)
        (Worth.link s Ω j D) i := by
  unfold linkCell Booklet.sticker Still.both
  rw [Still.reg (h := slots)]

private lemma episode_limit (roast : Roasts o l) (income : o.Income l)
    (gear : (H.ore S).gears = B.gears) (v : s.Stays t.venue) (p : Parallel s b)
    (ep : a.shot.Episode H L dim f i t)
    (sub : A i ⊆ a.shot.mask i)
    (rwrites : ∀ᶠ j in (a.shot.year i).f,
      A j = A i ∧ a.shot.year j = a.shot.year i ∧ (a.m j).tray = (a.shot.back j).tray)
    (reg : ∃ X Y, Q.Registered (a.shot.year i) ⟨X,Y,A i,a.shot.z⟩ t)
    (good : d.Good (a.shot.year i) Ω) (Dpos : 0 < D) (Wpos : 0 < a.W)
    (gap : a.W < (b.j - d.q.1 - d.q.2) * D)
    (fit : ∀ᶠ j in (a.shot.year i).f,
      b.j * D ≤ (a.shot.h j).c.W ∧ a.W ≤ (a.shot.h j).c.W) :
    Tendsto (fun j => snow Q d a H v Ω D j (A j)) (a.shot.year i).f (𝓝 0) := by
  obtain ⟨X,Y,reg⟩ := reg
  have := ep.ci
  have sl : (A i).slots = s.slots := by
    simpa only [Spire.slots,p.x,p.y] using reg.part.slots
  have ne : (A i).Nonempty := by
    have := s.x_mem
    rw [← sl] at this
    obtain ⟨_,m,_⟩ := Finset.mem_image.mp this
    exact ⟨_,m⟩
  have fisc : (vault a.shot.series t (H.ore S) v sl (a.shot.year i)).Fiscal _ :=
    Spark.Solvent.reg_fiscal (k := a.shot.series) (mask := a.shot.mask i) ep.results.solvent sub ne _
  have jp := good.fits.left.1.trans good.fits.left.2
  have test : Test (c := (Terrain.land (fun _ => t) t a.shot.z).capsule
      (fun _ => o.vox) (H.ore S).gears ⊤ (A i)) s (a.shot.year i)
      (fun j => redirect o S ((A i).withZoom (a.shot.z j)) (Q.sale d j))
      Ω b.j D a.W := by
    rw [gear]
    have hv := (income ep.climate ep.fits (ep.morning.valid.sub sub) ne).valid
    exact roast.cooks p reg hv good Dpos Wpos gap
  refine (frost_succession _ _ _ _ _ fisc (L := holders a.shot.h)
    (fun j => (ep.equipped j).sal) (mul_pos jp Dpos).le fit test).congr' ?_
  filter_upwards [rwrites] with j w
  unfold snow
  rw [w.1, linkCell_static v sl, w.2.1]
  let k :=
    (vault a.shot.series t (H.ore S) v sl (a.shot.year i)).sticker (holders a.shot.h)
      (Worth.link s Ω b.j D) j
  exact x.wrap (a.m j) (a.e j) (flap := a.flap j) w.2.2
    (fun _ spark => drift Q d H spark a.W j (A i) k = drift Q d H (x.spark _ _) a.W j (A i) k) rfl

theorem snow_limit
    (roast : Roasts o l) (income : o.Income l) (gear : (H.ore S).gears = B.gears)
    (v : s.Stays t.venue) (p : Parallel s b) (book : a.shot.Booked f) (fits : t.Fits f)
    (earn : a.shot.Earnings H L dim f) (flake : Flake a A) (gate : Gate a A Q)
    (good : d.Good U Ω) (Dpos : 0 < D)
    (gap : a.W < (b.j - d.q.1 - d.q.2) * D) :
    Tendsto (fun i => snow Q d a H v Ω D i (A i)) U.f (𝓝 0) := by
  have tr : ∀ᶠ i in U.f, (a.m i).tray = (a.shot.back i).tray :=
    book.ok.tray.mono fun _ t => t.trans (book.back _).symm
  obtain ⟨δ,pos,nears⟩ := good.nears
  have fit : ∀ᶠ i in U.f, b.j * D ≤ (a.shot.h i).c.W ∧ a.W ≤ (a.shot.h i).c.W := by
    filter_upwards [book.deep.eventually (eventually_ge_atTop (b.j * D))] with i hi
    have e : (a.shot.h i).c.W = a.e i := earn.ground.high _
    exact ⟨hi.trans e.ge,(book.high i).trans e.ge⟩
  refine tendsto_iff_forall_eventually_mem.mpr fun _ h => a.shot.epoch.eventually_iff.mpr ?_
  filter_upwards [flake.sub,flake.frozen,a.shot.epoch.fixed,a.shot.epoch.eventually_iff.mp tr,
    earn.episodes,gate,a.shot.epoch.eventually_iff.mp nears,a.shot.epoch.eventually_iff.mp fit]
    with i sub frz fix tr ep reg nears fit
  have epi := ep t ⟨fits.legal.climate (.of_forall fun _ => rfl),fits⟩
  exact episode_limit roast income gear v p epi sub (frz.and (fix.and tr)) reg
    ⟨⟨good.reads,good.fits,δ,pos,nears⟩,good.inside⟩ Dpos book.pos gap fit h

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
