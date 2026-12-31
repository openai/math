module

public import OAI.NumberTheory.Langlands.LatticeModifications.Upgrade
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-!
# Invoice from diagonal upgrade, in the Well API

`Stair` expresses transfer between stickers, including to annual stickers
on constant Terrain. Given deployment on constant Terrain (`Bought`),
`arrival` yields rational invoices on variable Terrain.
`AnnualPass` requests good seasons with prices converging; `Obey`
implements coherent manifests for the auxiliary decks in the upgrade.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Stereo Oasis Supply PIT Anchor Almanac Filter KH
open scoped _root_.Topology

@[expose] section

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {s : Script}

section
variable {p : Nat.Primes} {l : S.Scope p}

def AnnualPass (D : Daylight S) (g : Dial l a) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {T t}, g.Pass D d T t →
    (∀ᶠ i in U.f, g.Open D (T i)) ∧ ∀ x, g.pair.face.White x → g.High x →
    Tendsto (fun i => g.price (T i) x) U.f (𝓝 (g.price t x))

def Obey (D : Daylight S) (ask : Terrain l (fun _ => a) → s.Request)
    (g : Dial l a) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {T t}, g.Pass D d T t →
   ∃ m : (s.theme I).Records, Theme.Patch.OK (ask ∘ T) d m

abbrev Admit (g : Dial l a) (x : Well l a U s) (k : Sticker I) :=
  k.Focal (x.m.station U g.pair.face) ∧ g.High k.fare

variable {D : Daylight S} {ask : Terrain l (fun _ => a) → s.Request}
  {g : Dial l a} {x : Well l a U s}

private lemma admit (w : x.Licensed D ask g) (k : Sticker I) :
    k.Focal (x.m.station U g.pair.face) ↔ k.Focal (hall x.d g.pair.face 5) := by
  have e : x.m.kit =ᶠ[U.f] x.d.kit := w.ok.tray.mono fun _ q => congrArg Tray.kit q
  exact ⟨fun h => focal_shift h rfl rfl e rfl rfl id,
    fun h => focal_shift h rfl rfl e.symm rfl rfl id⟩

private lemma ships (w : x.Licensed D ask g) (k : Sticker I) :
    k.shipment g.b.x g.b.z x.m.tray =ᶠ[U.f]
      fun i => manifest g.b.x g.b.z (x.d.tray i) (k.bag i) :=
  w.ok.tray.mono fun i e => congrArg (fun t => manifest g.b.x g.b.z t (k.bag i)) e

lemma Echo.season {f} {T : I → Terrain l (fun _ => a)}
    {π : J → I} {E : U.Epoch} {E' : V.Epoch}
    (e : Echo π E E') (p : Tendsto π V.f U.f)
    (h : Terrain.Season U f T) (s : Terrain.Season.In f T E) :
    Terrain.Season.In f (T ∘ π) E' := by
  rcases e with e|e
  · exact (p.eventually s).mono fun j g => g.reindex ⟨_, e j⟩
  · exact (p.eventually h.fits).mono fun j g =>
      (g.fitting ((e j).mono fun _ q => congrArg T q)).season

end

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} (o : Outpost B) {l : S.Scope o.p}
  (D : Daylight S) (ask : Terrain l (fun _ => a) → s.Request)
  (g : Dial l a)

abbrev book (x : Well l a U s) (k : Sticker I) :=
  prospectus o g.b x.T (k.shipment g.b.x g.b.z x.m.tray)

def Bought (R : Set (l.RootDay a)) :=
  ∀ {I : Type} {U : UFrame I} {x : Well l a U s},
    x.Licensed D ask g → x.T = (fun _ => x.t) →
    ∀ k : Sticker I, Admit g x k → ∀ w : ℝ, 1 ≤ w →
    Static R U (book o g x k) (g.price x.t k.fare) (fun _ => w)

def Stair (R : Set (l.RootDay a)) (L : Fare → Prop) :=
  ∀ {I : Type} {U : UFrame I} {x : Well l a U s},
    x.Licensed D ask g → ∀ W : I → ℝ, Tendsto W U.f atTop →
    ∀ k k' : Sticker I, Admit g x k → Admit g x k' → k.fare = k'.fare →
    Multi.Level R L U (book o g x k) (book o g x k') W

variable {o D ask g} {R : Set (l.RootDay a)} {L : Fare → Prop}

private def form (o : Outpost B) {l : S.Scope o.p} (g : Dial l a) : Form o g.b :=
  fun _ _ => prospectus o g.b _ _

private lemma venueHall (stair : Stair o D ask g R L) (ob : Obey D ask g)
    {d : Deck U} {T t} (w : g.Pass D d T t) {x} (hi : g.High x) :
    Hall R L (form o g) x g.pair.face 5 T d := by
  obtain ⟨m,q⟩ := ob w
  have r : Well.Licensed ⟨d,T,t,m⟩ D ask g := ⟨w,q⟩
  intro W hw k k' e e' p p'
  exact level_congr (form o g) (ships r k) (ships r k')
    (stair r W hw k k' ⟨(admit r _).mpr p,e.symm ▸ hi⟩ ⟨(admit r _).mpr p',e'.symm ▸ hi⟩
      (e.trans e'.symm))

theorem arrival (yr : AnnualPass D g) (ob : Obey D ask g)
    (home : Bought o D ask g R) (stair : Stair o D ask g R L)
    {x : Well l a U s} (w : x.Licensed D ask g)
    (k : Sticker I) (a : Admit g x k) :
    Multi.Paid R L U (book o g x k) (g.price x.t k.fare) := by
  obtain ⟨F,u,h,row⟩ := w.pass.under
  obtain ⟨op,price⟩ := yr w.pass
  have nh : g.pair.face.Nonempty := ⟨_,Finset.mem_union_left _ g.left.property⟩
  have c := w.pass.approval
  refine paid_congr (form o g) (ships w k).symm <|
    upgrade (form o g) k u w.pass.covers nh ((admit w _).mp a.1)
      (price _ a.1.white a.2) (venueHall stair ob w.pass a.2) ?_ ?_
  · intro J V e u' c' π p echo
    refine venueHall stair ob
      ⟨⟨c.toOpen,c.climate.pullFamily p,p.eventually c.sync⟩,c',
        F,u',h.reindex ⟨_,p⟩,fun z m => (echo z m).season p h ?_⟩ a.2
    exact row _ (u.valid.first_mem u.nonempty)
  · filter_upwards [op,h.fits,c.sync] with i oi f s
    intro J V e u' c' _ _ l q fc w hw
    have cl := (f.mono (u'.covered c')).legal
    have pass : g.Pass D e (fun _ => x.T i) (x.T i) :=
      ⟨⟨oi,cl.climate (.of_forall fun _ => rfl),.of_forall fun _ => s⟩,
        c',F,u',(f.const V).season,fun _ _ => (f.const V).seasonIn _⟩
    obtain ⟨m,r⟩ := ob pass
    have lic : Well.Licensed ⟨e,(fun _ => x.T i),x.T i,m⟩ D ask g := ⟨pass,r⟩
    change Static R V _ (g.price (x.T i) k.fare) _
    rw [← q]
    exact static_congr (form o g) (ships lic l)
      (home lic rfl l ⟨(admit lic _).mpr fc,q.symm ▸ a.2⟩ w hw)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
