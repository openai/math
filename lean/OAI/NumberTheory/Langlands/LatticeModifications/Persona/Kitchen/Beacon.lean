module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen.Baker
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.Notch
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.Full
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln.KilnRun

/-!
# Mountain radio

A Persona kitchen sustains a kiln through the supported slits;
the full slit alone gives the station beacon.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
open Lander Author Mandate Iris Cuisine Quest
open Supply Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {b : Album x U} {y : ℕ → S.QuakeShape}
    {a : Persona b y} {d : Dealer S} (k : a.Kitchen d)

open Stamen

omit [GenericKit] [Serre.Available] in
lemma cost {t : Terrain l y} {g : Face} {H : PIT.Qty} {u}
    (here : t.sched.paint g (fun i => H i) = u) (z : ℚ) :
    gateGross S u z = Plate.volume t g (z • H) := by
  rw [gateGross,← here,← map_smul,Plate.volume]
  have : (z : ℝ) • (fun i : g => (H i : ℝ)) = fun i : g => ((z • H) i : ℝ) := by
    ext i
    simp [smul_eq_mul]
  rw [this]

variable (a) (j : ℚ) (Ω : Worth.Mask S)

abbrev meter := BeamTest.meter a.cab.Z a.cab.year a.cab.W Ω j

abbrev gems (m : Worth.Mask S) := opal a.cab a.curtain j (Ω ⊓ m)

variable {a} [PIT.ShadeTools]
include k

lemma vapor {m} (h : m ≤ Ω) :
    Evaporates (station a.cab) (gems a j Ω) (recipe a.cab a.curtain j) (Snow a.site j) m :=
  evaporates _ _ _ (k.shines j) (a.down k.ground) h

lemma red : ∀ t ∈ P.win.slits b.W U, Red U (meter a j Ω) (gems a j Ω) t := by
  rintro _ ⟨n,⟨hn,hn'⟩,r,nr,rfl⟩
  refine ⟨n,fun _ => r, ?_, Eventually.of_forall (fun _ => nr.reads),rfl⟩
  have pos := zero_lt_one.trans_le hn
  refine ⟨pos, hn', Eventually.of_forall (fun i => ⟨(k.balance i).factor,nr.compatible⟩),
    fun _ _ => (a.down k.ground).mono fun i hi => ⟨_,hi,?_,fun _ _ _ => opal_reduces _ _ _ hi ..⟩⟩
  have w : (a.cab.h i).width = b.W := k.ground.width i
  have e : (meter a j Ω).τ i ((meter a j Ω).W - n) = (a.cab.h i).alpha (b.W - n) := by
    change (a.cab.h i).alpha ((a.cab.h i).width / b.W * (b.W - n)) = _
    rw [w, div_self (pos.trans_le hn').ne', one_mul]
  rw [e]
  exact nr.aligned _ (k.playing.high i) _ hi

lemma beacon (p : 0 < j) (h : 0 < Worth.mass Ω Ω) :
    KilnBeacon d a.cab a.curtain j Ω := by
  intro _ _ _ _ s _ hi hp δ hd n z y hz hy w t price
  obtain ⟨_,e⟩ := k.warranty Ω h
  exact k.kiln.burn k.watts.some (k.vapor j Ω hi)
    (e.gate s j (by exact_mod_cast p) y hy δ hd _ hi n hp)
    (fun z _ => cost s.here z)
    (k.red j Ω _ (Window.full_slit k.civil U k.playing.w))
    hz w ((cost s.there y) ▸ price)

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
