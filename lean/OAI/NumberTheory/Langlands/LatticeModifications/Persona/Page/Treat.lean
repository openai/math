module

public import OAI.NumberTheory.Langlands.LatticeModifications.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Oscillate
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln.KilnRun
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weft

/-!
# A uniform tester for a marked satellite
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page

open Supply PIT Cuisine Quest Iris Lander Author Clearance Stamen
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    {I : Type} {U : UFrame I} {b : Album x U}
    {a : Persona b y} [Serre.Available.{0}]
variable {d : Dealer S} {D : Domain S.clock} {o : Thermo a.twin} {bid : Bid}
  {τ : Mountain.Task (Worth.Mask S)} {δ : ℝ} {v : ℚ} (t : a.Page d D o bid τ δ v)
include t
variable (k : a.Kitchen d)


variable [Haul.Ready] [ShadeTools]

theorem treat
    {m} (stamp : Final (station a.cab) m) {Y}
    (fuel : Coal _ ((station a.cab).onSlots {a.site.s.y}) (Slots.markers m {a.site.s.y})
      (o.Y.width v) 1 Y)
    (w : k.heat.setting.Watts) :
    Tan (s := station a.cab) w {a.site.s.x} (recipe a.cab a.curtain τ.a) τ.mask (P.win.slits b.W U)
      (Target o) (o.Y.width v) (Slots.markers m {a.site.s.x}) Y
      (a.grant τ).rate⁻¹ (2 ^ o.d * bid.damage δ) := by
  obtain ⟨_,e⟩ := k.warranty _ t.ok.2
  have rate : (a.grant τ).rate⁻¹ = 1 * (S.clock.kappa 0 a.site.s.w *
      Worth.mass τ.mask τ.mask * (τ.a : ℝ) ^ S.clock.totalDim) := by
    change (_ * _ * _ : ℝ)⁻¹⁻¹ = _
    rw [one_mul, inv_inv, mul_comm _ (S.clock.kappa ..)]
  rw [rate]
  have g := (k.shines τ.a).good
  refine k.kiln.tan w (k.vapor τ.a _ le_rfl)
    (e.gate t.call _ (by exact_mod_cast t.ok.1.1) _ t.asks _ t.small _ le_rfl t.narrow t.ok.2)
    (fun z _ => Kitchen.cost t.call.here z)
    stamp (k.red _ _) ?_ k.balance g fuel zero_lt_one
  intro q hq _
  obtain ⟨snow,rim⟩ := t.rim hq
  have e : (station a.cab).F.onSlots {a.site.s.x} = a.site.X := k.ready.good.fx
  obtain ⟨_,z⟩ := fuel.swell
  let ori := Sponge.Orientation.xy a.twin
  have iso : Sponge.Neuters (station a.cab) a.cab.bare.lamp :=
    fun f u v => (PIT.Tape.neutral_iff_meal k.balance u v f).mp
  refine ⟨snow, e.symm ▸ rim,
    k.kiln.shuttle (ori.fabric k.ready) k.balance iso g stamp z snow ?_⟩
  obtain ⟨_,age⟩ := (ori.primed k.ready).age
  refine ⟨_,?_,age.aboard⟩
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page
