module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial

/-!
# To clear for a painting comparison, prepare each ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Wall Emission Lab Probe

namespace Clearance

section

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {D E ι κ σ : Type} [AddCommGroup D] [AddCommGroup E] [Fintype σ]
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} [Serre.Available.{0}]
    (y : x.Painting U F m D ι) (z : x.Painting U G n E κ)
    (φ : D →+ E)

/-- Ray cleared along the comparison by a printable spoke. -/
def Ray (θ : ℚ →+ Entry I D) : Prop :=
  ∃ (p : Forge (x.machine m)) (q : p.Revision (x.machine n).R),
    p.Stocks y.edict.st y.edict.guard ∧
    p.Backs θ y.edict ∧ (p.revise q).Backs (forward φ θ) z.edict ∧
    p.Prints y.edict.st q

structure Rigged (r : ℝ) (θ : σ → ℚ →+ Entry I D) : Prop where
  src : y.edict.Basic
  dst : z.edict.Basic
  setup : y.bill.Setup
  rise : Theme.Records.Augment U F m G n r
  clock : ∃ b j d, x.Age U b j d F m
  years : ∀ᶠ i in U.f, (n i).Sound
  ray : ∀ i, Ray y z φ (θ i)

def Runs (r : ℝ) (θ : σ → ℚ →+ Entry I D) : Prop :=
  ∀ (i : (x.stage U).Includes F m G n) (eff),
    let f := y.slide z i φ eff
    ∃ d : σ → ℕ,
    ∃ (a : Abacus (x.machine m) D (Line ℚ d))
      (b : Abacus (x.machine n) E (Line ℚ d)),
    a.Valid y.bill (compass y.head θ) 1 (.id _) ∧
    b.Valid z.bill (compass z.head (fun i => forward φ (θ i))) (r⁻¹) f ∧
    Slider (M := x.machine m) (R := (x.machine n).R) y.bill z.bill φ f a b

end

class Law : Prop where
  runs [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {D E ι κ σ : Type} [AddCommGroup D] [AddCommGroup E] [Fintype σ]
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records}
    {y : x.Painting U F m D ι} {z : x.Painting U G n E κ}
    {φ : D →+ E} {r : ℝ} {θ : σ → ℚ →+ Entry I D} :
    Rigged y z φ r θ → Runs y z φ r θ

variable [Serre.Available.{0}] [Law]

lemma Rigged.link
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {D E ι κ σ : Type} [AddCommGroup D] [AddCommGroup E] [Fintype σ]
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records}
    {y : x.Painting U F m D ι} {z : x.Painting U G n E κ}
    {φ : D →+ E} {r : ℝ} {θ : σ → ℚ →+ Entry I D}
    (g : Rigged y z φ r θ)
    {k l} (a : y.bill.Stocked k) (b : z.bill.Stocked l)
    (h : Welcome (M := x.machine m) (R := (x.machine n).R) y.bill z.bill φ)
    {L} (span : Spans (compass y.head θ) L y.head.cone)
    (p : Route ι κ)
    (route : ∀ v, (compass z.head (fun i => forward φ (θ i))).route v =
      p ((compass y.head θ).route v))
    (i : (x.stage U).Includes F m G n) (eff) :
    Nonempty (TillLink y.bill z.bill (y.slide z i φ eff) L p r) := by
  obtain ⟨d,u,v,c,f,s⟩ := Law.runs g i eff
  exact ⟨h.link s c f a b span.covers span.enters route⟩

end Clearance
end OAI.NumberTheory.Langlands.LatticeModifications.Teller
