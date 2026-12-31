module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Postcard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Copy
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.MixerLens
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Paired

/-!
# Wheel pairing across a lens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

/-- Auxiliary matching supply for exact rational rank corrections. -/
def MintAux (L : Lens e U e') :=
  ∀ n : ℕ, 0 < n →
    ∃ A X, Nonempty (L.Cross A X) ∧
      B.rank A = (n:ℝ)⁻¹ ∧ ∀ᶠ i in U.f, (B' i).rank (X i) = (n:ℝ)⁻¹

variable {L : Lens e U e'} (C : L.Grade R R')

namespace Capsule

variable {β : Type} (P : Blueprint)
variable (pass : ℕ → β → ButtonPass R) (pass' : ∀ i, ℕ → β → ButtonPass (R' i))

/-- Ability to reissue matched sparks on old chips. -/
def MintChip (K : Kit) (F : Face) :=
  ∀ k d A, Forge.Chip P.x P.mark K F A k A →
    ∀ v, pass k d A v → ∃ w, C.MoverRel v w ∧ ∀ᶠ i in U.f, pass' i k d A (w i)

end Capsule

/-- Public API for matched annual capsules and frames. -/
class PairMintLaw : Prop where
  pair [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
    {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
    {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}
    {L : Lens e U e'} {C : L.Grade R R'} {β : Type} [Finite β] {P : Blueprint}
    {pass : ℕ → β → ButtonPass R} {post : ∀ i, ℕ → β → ButtonPass (R' i)}
    {K : Kit} {F : Face} {K' : I → Kit} {F' : Face}
    {c : Capsule R P.n β} :
    F ⊆ F' → (P.mark ≠ none → F.slots = F'.slots) →
    (∀ᶠ i in U.f, K ≤ K' i) →
    MintAux L → Capsule.MintChip C P pass post K F →
    c.Packed P K F B.rank pass →
    ∃ (l : Capsule R P.n β) (r : ∀ i, Capsule (R' i) P.n β),
      (l.k = c.k ∧ l.foot = c.foot ∧ l.Packed P K F B.rank pass) ∧
      (∀ᶠ i in U.f, (r i).k = c.k ∧ (r i).foot = c.foot ∧
        (r i).Packed P (K' i) F' (B' i).rank (post i)) ∧
      ∀ d, Grid.Matched C (l.frame d) (fun i => (r i).frame d)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
