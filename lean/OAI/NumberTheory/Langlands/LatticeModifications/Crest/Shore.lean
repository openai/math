module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Static Shores

A `Shore` has Year gear to form an Era Persona:
a Licensed Well over static terrain along a Dial,
and Album with its two widths. Holds the `Gleam`
interface with Meter, and the general Era
Career/Film abbreviations `career` and `reels`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Oasis Supply Stereo Author Lander Anchor Almanac PIT Cuisine.Tide Filter
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  {a : S.QuakeShape} {I : Type} {U : UFrame I}
  (D : Daylight S) (g : Dial l a)

@[expose] section

structure Shore (U : UFrame I) where
  t : Terrain l (fun _ => a)
  d : Deck U
  m' : ((m.script S).theme I).Records
  lic : (⟨d,fun _ => t,t,m'⟩ : Well l a U _).Licensed D h.plate.ask g
  b : Album h.tape U
  fleet : b.H = H
  w : 1 ≤ b.W
  high (i) : b.W ≤ b.e i
  deep : Tendsto b.e U.f atTop

abbrev career (U : UFrame I) (c : ((m.script S).theme I).Records)
    (W : I → ℝ) (f : Face) : Career s U (fun _ => m.outpost.sys) :=
  ⟨fun i => ⟨(m.issuer h.polished).tailor,Cloud.normalize (W i)⟩,c,f⟩

abbrev reels (U : UFrame I) (c : ((m.script S).theme I).Records)
    (W : I → ℝ) (f : Face) : (career h U c W f).Film W :=
  fun i => negative h (c i) (W i)

variable [Serre.Available.{0}]

/-- Static episode gate for an Era campaign on a terrain. -/
def Passport {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
    {n : Banner l a} {t : Terrain l (fun _ => a)} {s : I → Shipment}
    (Q : Placard o n (fun _ => t) s) (d : Deck U) (k : Sticker I) : Prop :=
  ∀ᶠ i in U.f, ∃ X Y, Q.Registered (d.epoch.inn i)
    ⟨X,Y,(k.bag i).pay,fun j => (d.tray j).badgeZoom⟩ t

variable {h}
namespace Visor
variable {b : Album h.tape U} (r : Persona b (fun _ => a))

abbrev backdrop := fun _ : I => r.site.t

abbrev cv := career h U r.m (fun _ => b.W) r.site.F
abbrev films := reels h U r.m (fun _ => b.W) r.site.F

abbrev plan (n : Banner l a) (k : Sticker I) :=
  (cv r).offer (backdrop r) n k

variable (k : Buoy I B.N.op)

abbrev z := (cv r).radio k
abbrev negatives := (cv r).footage (films r) k
abbrev Meter (c : ℝ) := (negatives r k).Primed U (backdrop r) c

end Visor

variable {D g}

namespace Shore

variable (x : Shore h D g U)

abbrev well : Well l a U (m.script S) := ⟨x.d,fun _ => x.t,x.t,x.m'⟩
abbrev persona : Persona x.b (fun _ => a) :=
  ⟨g.site x.t,x.lic.pass.approval.good.stays,x.d,x.m'⟩

abbrev cv := Visor.cv x.persona
abbrev film := Visor.films x.persona
abbrev plan := Visor.plan x.persona g.b
abbrev openFor (k : Sticker I) := k.Focal x.cv.st ∧ g.High k.fare

def Rate (k : Buoy I B.N.op) (c : ℝ) :=
  Tendsto (fun i => Fnd.rank (k.aux i) * x.cv.st.unit k.mark i) U.f (𝓝 c)

abbrev Buyer (k : Buoy I B.N.op) := g.High k.fare ∧ k.Valid x.cv.lot

structure Gleam : Prop where
  passport (k) : x.openFor k → Passport (x.plan k) x.d k
  loads (k) : x.openFor k → ∃ Y c, 0 < c ∧ x.Buyer ⟨k,Y⟩ ∧ x.Rate ⟨k,Y⟩ c
  lights (k) : x.Buyer k → ∃ c, x.Rate k c ∧ Visor.Meter x.persona k c

omit [Serre.Available] in
lemma adm {k} (v : x.Buyer k) : x.openFor k.toSticker :=
  ⟨v.2.focal, v.1⟩

omit [Serre.Available] in
lemma play : x.persona.Playing := by
  have p := x.lic.pass
  obtain ⟨f,u,w,_⟩ := p.under
  exact ⟨p.approval.good,x.w,x.high,x.deep,x.lic.ok,p.covers,f,u,w.fits.exists.choose_spec⟩

end Shore

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available] in
lemma pass_ci {d : Deck U} {T t} (p : g.Pass D d T t) : U.CI := by
  obtain ⟨_,u,_⟩ := p.under
  obtain ⟨a,e⟩ := u.nonempty
  exact (u.valid.tempo a e).ci

omit [Serre.Available] in
lemma Shore.ci (x : Shore h D g U) : U.CI := pass_ci x.lic.pass

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
