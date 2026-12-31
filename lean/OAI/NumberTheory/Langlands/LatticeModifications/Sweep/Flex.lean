module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Half
import OAI.NumberTheory.Langlands.Price.Rank

/-!
# Flexible attachments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {X Y : RatSlot}

/-- A strengthening of Advance, convenient for display changes
where all we have are iso comparisons (not commuting with the
external action). All that counts about the arrow from an incoming
cell is how much rank it hits at y, in comparison with β's. -/
def Flex (G : Grid) (n : ℕ) (p : Port X) (q : Port Y)
    (C D η : ℝ)
    {S : X.Act ⥤ Y.Act} {L : X.Coef ⥤ Y.Act}
    (β : (X.Γ (G.label n) ⋙ L) ⟶ S) (y : ℚ) : Prop :=
  ∀ {k e h A}, OnTrack G p (n+1) k e h A →
    ∀ {M : X.Coef}, X.Q.Icc (-k) (-k) M →
    ∀ {B} {a : L.obj M ⟶ S.obj A} {b : S.obj A ⟶ B},
      Y.Act.tri a b →
      miss Y.Q (-k-1/2) ((Y.Γ y).map a) ≤
        miss Y.Q (-k-1/2) ((Y.Γ y).map (β.app A)) →
      OnTrack G q n (k-1) (C * (e + η * h)) (D * (h + X.Q.mass M)) B

variable {G : Grid} {n : ℕ} {p : Port X} {q : Port Y}
  {C D η : ℝ} {S : X.Act ⥤ Y.Act} {L : X.Coef ⥤ Y.Act}
  {β : (X.Γ (G.label n) ⋙ L) ⟶ S} {y : ℚ}

lemma Flex.advance (a : Flex G n p q C D η β y)
    (whole : X.Q.IsIntegral) (exact : TriCat.Exact (Y.Γ y)) (seed : Seeded L y) :
    Advance G n p q C D η β := by
  intro k e h A t M v hv B b tri
  apply a t hv.pure tri
  rw [(Y.Γ y).map_comp]
  have hit := hv.map whole (seed.1.comp exact) (seed.2 y le_rfl)
  exact (congrArg (_ - ·) (Y.Q.rk_comp_epi hit.epi ((Y.Γ y).map (β.app A)))).le

/-- StepFare with flexible advance certificate. -/
def FlexFare (G : Grid) (b : Book) (n : ℕ) (K C : ℝ) : Prop :=
  ∀ {X Y : RatSlot} {q : Tests Y} {S : X.Act ⥤ Y.Act} {err D},
    b.Seat G X → b.Seat G Y → Glides G n S K →
    K ≤ D → Transmits n S err q K D →
    Launch G n q.port C D S err ∧
    ∀ {L : X.Coef ⥤ Y.Act} {p : Tests X} {y : ℚ} {η g}
      (β : (X.Γ (G.label n) ⋙ L) ⟶ S),
      G.label n ≤ y → y ≤ G.label n + 1 → Seeded L y → Bare L q D →
      0 ≤ η → p η g → Vouches err g β y K →
      Flex G n p.port q.port C D η β y

/-- API: knowing the uniform kinematic and error constants the
one-step theorem determines a fare. It does not depend on menu size,
`D`, aperture, or station. -/
class FlexAPI : Prop where
  fee (G : Grid) (b : Book) (n : ℕ) {K : ℝ} : 1 ≤ K →
    ∃ C : ℝ, 1 ≤ C ∧ FlexFare G b n K C


lemma FlexFare.stepFare {b : Book} {K : ℝ} (fare : FlexFare G b n K C) :
    StepFare G b n K C := by
  intro X Y q S err D x y gl kd trans
  obtain ⟨launch,r⟩ := fare x y gl kd trans
  refine ⟨launch, ?_⟩
  intro L p t η g β yl yr seed bare hn pg v
  exact Flex.advance (r β yl yr seed bare hn pg v) x.whole (y.budget.exact _) seed

lemma FlexAPI.step (h : FlexAPI) : StepAPI := by
  constructor
  intro G b n K hk
  obtain ⟨C,f,fee⟩ := FlexAPI.fee G b n hk
  exact ⟨C,f,fee.stepFare⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
