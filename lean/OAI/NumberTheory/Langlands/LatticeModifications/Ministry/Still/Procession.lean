module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Barrel
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance

/-!
# Readiness of a stationary shooting
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still

open CategoryTheory.Langlands

open Filter Supply Lander Custodian Costume Emission Worth
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {v : Vocalist R q C} {x : Tape P v.vox}
  (a : Still x U t) (H : Fleet R q)

abbrev parade (f : Face) : Parade H t a.shot.b where
  f := f
  C := C
  v := v
  z := a.shot.z
  light := a.shot.series

variable {a H} {f g : Face}
  {Pch : Legend.Patch l} {d : Finset ℕ → ℝ → ℝ}

lemma ready (h : x.Stock H) (b : a.shot.Booked f)
    (e : a.shot.Wages H Pch d f)
    (fit : Terrain.Fits f t) :
    (a.parade H f).Ready a.d where
  days := by
    filter_upwards [e.episodes, h.wired b.slated] with i day p
    have ep := day t ⟨fit.legal.climate (Eventually.of_forall fun _ => rfl),fit⟩
    exact {
      member := h.member
      fits := fit
      ci := ep.ci
      morning := ep.morning
      equipped := Eventually.of_forall ep.equipped
      behind := ep.behind
      lane j _ _ eq := congrArg (a.shot.back j).tray.zoom eq
      plugged := p }
  deep w := a.d.epoch.eventually_iff.mp <|
    (b.deep.eventually (eventually_ge_atTop w)).mono fun i hi =>
      hi.trans (e.ground.high i).ge

variable {s₀ : Spire l} (w : s₀.Stays t.venue)

lemma prints_single (side) (sub : g ⊆ f) (slots : g.slots = {s₀.slot side}) :
    (a.parade H f).Prints g {s₀.slot side}
      (fun e => atOne w side e)
      (a.single H w side) :=
  ⟨sub, slots, Finset.singleton_nonempty _, fun _ e => a.page H (atOne w side) e⟩

lemma display (ready : (a.parade H f).Ready a.d)
    (sub : g ⊆ f) (slots : g.slots = s₀.slots)
    (k : PIT.Dials I) :
    (a.parade H f).Display (a.wheel g k) a.d (a.both H w) :=
  ⟨w, ⟨sub, slots, ⟨_,s₀.x_mem⟩, fun _ e => a.page H w.both e⟩, ready⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still
