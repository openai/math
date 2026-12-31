module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Changegear
public import OAI.NumberTheory.Langlands.LatticeModifications.Performer
public import OAI.NumberTheory.Langlands.LatticeModifications.Headwaters
public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Gale
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Jeweler
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Reload

/-!
# Funding at an actual Ground

Support for activations in `Blueprint`. Pitches, earnings and policy wages.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open ArithmeticShtukas

open Set

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate _root_.Filter Sleeve
open scoped Flume

section

/-- Two regularities needed at approved rounds. -/
def Glory : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y} {I : Type} {M : Machine I}
    [Flume] [Serre.Available.{0}]
    {j : Jubilee P} {r : Cab M P} {a : Staff M} {c},
    j.σ.Waters → j.H.D.A.Usable → j.Wages r c a →
    Ribbon.Fiat.Activated j r a ∧ Gold.Sparkles j r a

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P} {I : Type}

lemma tracks_of_sparkles [Serre.Available.{0}]
    {M : Machine I} {r : Cab M P} {a : Staff M}
    {j : Jubilee P} {c} (w : j.Wages r c a) (s : Gold.Sparkles j r a) :
    Tracks r a j := by
  refine ⟨⟨_,w.radiance.valid⟩,?_⟩
  intro h pos x y d flash z l₁ l₂ opens b
  exact s.crossbar (h := h) ⟨h,pos,le_rfl⟩ z x y d b l₁ l₂ (opens _) (opens _)
    (flash.weaken le_rfl inf_le_left)

section
variable [HaveLocale] [Flume] [Serre.Available.{0}]
  {M : Machine I} {r : Cab M P} {a : Staff M}
  {q : Policy H} {e : ℕ → Book H} {J : UFrame ℕ}

lemma Series.edition
    (glory : Glory)
    {c : Census} {g : Sovereign}
    (headwaters : g.Headwaters)
    (valid : a.Valid r.U)
    (pre : r.Prelude c g)
    (usable : H.D.A.Usable)
    (flare : q.Aglow)
    (s : Series e q r.W)
    (k : Primetime.Booth r.bare) (tail : J.f ≤ atTop) :
    (q.boost e).Poised J (q.slate r k) c g q.j (press r a) := by
  apply s.poised k tail
  intro i Ω _ o _ ok
  have w := pre.wages o.j ok a valid
  obtain ⟨act,spark⟩ := glory (headwaters ok.accept) usable w
  have tracks := tracks_of_sparkles w spark
  exact ⟨(s.posted i).paid flare act, (s.posted i).crossed tracks⟩

end

abbrev Policy.battery (q : Policy H) (d : Bool) :=
  Fort.battery H q.lounge.weave (q.commission d).stamp (q.commission d).U

lemma Book.Posted.buy {q : Policy H} {e : Book H} {W}
    (s : e.Posted q W) (d : Bool) :
    (q.battery d).Prices e.n (e.rig d) (e.ray d 1) := by
  change q.lounge.weave.Prices _ _ _ _ (cost (e.ray d 1))
  rw [e.axis_cost, Rat.cast_one, one_smul]
  exact s.spends d

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {f : o.Shop}
  {m : Actual B p} {H₀ : Fleet B.rates p} {h : m.Warranty f l H₀}
  {U : UFrame I} {b : Album h.tape U}
  {D : Daylight S} {c : Census}
  {J : UFrame ℕ}

abbrev badges (a : Year b P) (r : Bool → KH.Ribbon m.outpost S) :
    Primetime.Booth a.cab.bare :=
  fun i => ((Fort.narrow b (fun _ => r i)).duo ∅ 0 a.m).cut

def Policy.Stock (q : Policy H) (D : Daylight S) (c : Census)
    (r : Bool → KH.Ribbon m.outpost S) :=
  ∀ d, (q.battery d).Stocked D c P.t (P.side d) H.stamps (r d) q.A

variable {r : Bool → KH.Ribbon m.outpost S}

lemma Series.breezy
    {q : Policy H} {e : ℕ → Book H} {a : Year b P}
    (L : Fort.Fortified D c h) (eq : b.H = H₀) (yr : a.Live)
    (sh : Quest.CurtainFor a.cab) (down : sh.Down U)
    (s : Series e q b.W) (stock : q.Stock D c r)
    (tail : J.f ≤ atTop) :
    Breezy q e a.cab J (badges a r) sh := by
  intro d
  have pos := Fort.positioned_side yr.toCurrent yr.covers yr.ci down H d
  refine (Fort.gale L eq a H d (st := stock d) pos (fun i => (e i).rig d)
    (fun i => (e i).ray d) (J := J) (ε := fun i => (e i).d)
    (fun i => (s.posted i).run.le) (s.null.rat.mono_left tail) ?_
    ((q.slate a.cab (badges a r)).side d) rfl s.signed.pos s.signed.wider rfl).1
  exact fun i => ⟨(e i).n, (s.posted i).buy d, (s.posted i).buffer.le⟩

end

/-!
## Planner pitch

Construct a signed booster policy at the planner aperture with
the pantry credentials and bilateral unary clearances. The Primetime
zoom is then exactly the public one: static lease, geometry invoices,
and plaque crossings all agree.
-/

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Flume] [SpringAPI]

section
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author

variable {u : Nat.Primes} {l : S.Scope u}
  {B : Backdrop} {m : Actual B u}
  {g : Rise l Unit}
  {t : Terrain l (fun _ => g.y ())}
  {θ : Choreo.Tune l (g.y ())}
  {p : Zither.Plans g t θ}
  {v : Bool → S.FanMap} {o : Bool → KH.Ribbon m.outpost S}
  {r : Reservoir} {D : Daylight S} {c : Census}

lemma pitch
    (fuel : Moray.Fuel D r c m.outpost l)
    (ad : (θ.dial p.j).Open D t)
    (music : p.Harmonious D r)
    (jets : p.salon.flare.Jets)
    (clear : ∀ i, p.pantry.Clear D r p.K t (p.P.side i) (p.P.s.slot i) (v i) (o i))
    (limit : Threshold) :
    ∃ (H : Head p.P) (q : Policy H),
      q.zoom = p.harp.zoom v ∧ q.j = p.j ∧
      H.Enough c limit ∧ H.D.A.Usable ∧ q.Signed ∧ q.Aglow ∧ q.Stock D c o ∧
      (∃ r : ℝ, p.P.Clear r ∧ r * q.j ≤ q.τ) := by
  have stock := music.stock
  have z := stock.valid
  have dial : DialsBeta p.P := by
    intro _
    funext i
    exact congrArg (fun x => x.tag) music.stamp
  obtain ⟨H,L,A,stamp,en,glass,lt,s⟩ := pinning limit fuel.census
    (fuel.glass (g := g) 0).usable.portrait ad dial music.colors music.belt
    music.pos music.lt z.ordinary z.finite z.ready z.weave stock.mist v
  refine ⟨H,_,rfl,rfl,en,glass.usable,s,?_,?_,?_⟩
  · exact ⟨p.salon.flare, ⟨⟨_,z.weave⟩,stock.tour,jets,stock.tour.warp.2.2.1⟩, rfl⟩
  · intro d
    have hstamp : H.stamps = beta g := dial _
    rw [hstamp]
    exact Fort.stocked (clear d) fuel glass en.accepted (s.aligned d) lt
  · exact ⟨_,ad.clear, mul_le_mul_of_nonneg_right ad.ordered (Rat.cast_nonneg.mpr ad.aperture.le)⟩

end


end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
