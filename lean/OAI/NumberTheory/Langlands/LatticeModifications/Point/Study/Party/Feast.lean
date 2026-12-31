module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Tent

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party

open Wall _root_.Filter _root_.Topology

variable {I F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Beacon B I} {l : S.Scope o.p} {s : Study l I} {D : Dress}
  (P : s.Party o D)
  (b : Buffet)
  (snow : ℝ → Set (s.dome D))
  {rr : Roster} {sh : Shape rr} {A : Ordnance sh}

/-- ERA guarantee. -/
abbrev Heat (p : Pantry A) (T : p.I → ℝ) (m : p.V → ℝ) (U : p.r.Labels) :=
  b.Fired p T m U P.face P.backing P.dance (s.abroad D) snow (s.t.sched.harvest D.hull)

/-- Refund for any cheaply covered bid in snow. -/
def Cool (R ε : ℝ) :=
  ∀ᶠ ρ in 𝓝[>] 0, ∃ v ≤ b.B^b.n * R, ∀ E ⊆ snow (b.room ρ),
    E ⊆ s.abroad D →
    ∀ f, Soft E f → (∀ x ∈ E, f x ≤ b.get * b.room ρ) →
    Roast.Refund P.maskPic (P.face.env E f)
      (b.fee ρ) v ((s.lease o D).r s.u + 3*ε)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party
