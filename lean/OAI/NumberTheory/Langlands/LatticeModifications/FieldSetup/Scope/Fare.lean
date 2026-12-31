module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.Imprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Joint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace
import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Fare
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Paying imprint fares with average traces

Normalize the fare trace (or use any average when the mass vanishes).
Includes initial existence for a positive mass domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Worth Wall MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  [HaveLocale] (l : S.Scope p) (Ω : Mask S) (hΩ : (Ω : Set (Offset S.n F)).Nonempty)

def PaidAmounts (a : Mask S) (ν : (l.imprint hΩ).Trace) : Prop :=
  letI := (l.imprint hΩ).action
  ∀ s, IsClopen s → mass Ω a * ν.amount s =
    l.fare (Ω ⊓ a) ((l.imprint hΩ).plaques.diagram ⁻¹' s)

lemma exists_paid_average (a : Mask S)
    (hz : ¬ 0 < mass Ω a → ∃ ν, (l.imprint hΩ).Average ν) :
    ∃ ν, (l.imprint hΩ).Average ν ∧ l.PaidAmounts Ω hΩ a ν := by
  let := (l.imprint hΩ).action
  have ha : ((Ω ⊓ a : Mask S) : Set (Offset S.n F)) ⊆ Ω := fun _ h => h.1
  obtain ⟨ν,hν,h⟩ := (l.fareTrace_balanced hΩ ha).exists_average_amount_eq
    (c := mass Ω a) (l.fareTrace_total hΩ ha) hz
  refine ⟨ν,hν, fun s hs => ?_⟩
  rw [h, Setting.Trace.amount_eq _ hs]
  exact l.fareTrace_indicator hΩ ha _ s (fun _ => rfl)

lemma exists_imprint_average (h : 0 < mass Ω Ω) :
    ∃ ν, (l.imprint hΩ).Average ν := by
  obtain ⟨ν,hν,_⟩ := l.exists_paid_average Ω hΩ Ω (fun h' => (h' h).elim)
  exact ⟨_,hν⟩

variable {l Ω hΩ} {a : Mask S} {ν : (l.imprint hΩ).Trace}

lemma PaidAmounts.leg (h : l.PaidAmounts Ω hΩ a ν)
    (ha : 0 < mass Ω a) (b : Bool)
    (π : (l.imprint hΩ).Stone → (l.setting Unit).Stone) (hc : Continuous π) :
    letI := (l.imprint hΩ).action
    letI := (l.setting Unit).action
    (∀ x, π ((l.imprint hΩ).plaques.diagram x) =
      (l.setting Unit).plaques.diagram (Plaque.Geo.Track.leg b x)) →
    ∀ s, IsClopen s → ν.amount (π ⁻¹' s) =
      (l.setting Unit).plaques.μ ((l.setting Unit).plaques.diagram ⁻¹' s) := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  let := (l.imprint hΩ).action
  let := (l.setting Unit).action
  intro hπ s hs
  apply mul_left_cancel₀ ha.ne'
  rw [h _ (hs.preimage hc)]
  let r := (l.setting Unit).plaques.diagram ⁻¹' s
  have e : (l.imprint hΩ).plaques.diagram ⁻¹' (π ⁻¹' s) =
      Plaque.Geo.Track.leg b ⁻¹' r := by
    ext x
    simp only [r, Set.mem_preimage, hπ]
  rw [e, mul_comm]
  refine Eq.trans ((l.geometry_OK.pi Unit).fare_leg (k := (Ω ⊓ a : Mask S).functionUnit)
    (fun _ hx => hx.1) b ((l.setting Unit).plaques.diagram_preimage_mem hs)) ?_
  exact congrArg _ (Ω ⊓ a : Mask S).mass_functionUnit

omit [HaveLocale] in
lemma PaidAmounts.weight (h : l.PaidAmounts Ω hΩ a ν) :
    letI := (l.imprint hΩ).action
    ∀ r, mass Ω a * (l.imprint hΩ).weight ν r =
      l.fare (Ω ⊓ a) r.S / (l.geometry.pi Unit).vol.real (↑r.K) := by
  let := (l.imprint hΩ).action
  intro r
  rw [Setting.weight, ← mul_div_assoc, h _ ((l.imprint hΩ).plaques.clopen_extend r.large),
    (l.imprint hΩ).plaques.diagram_preimage_extend r.large]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
