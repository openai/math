module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Entry
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct

/-!
# Foundry API including jet link

Strengthened foundry statement retaining the jet choices. Also providing
base and zoom sequences of constructed jets from Stock.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open EN MT Arrows Filter

variable {K P : GField} (S : Stock P)

/-- Base jets constructed from shop inputs. -/
def Stock.WithJets (ds : S.JetSeq) : Prop :=
  ∀ v j (h : v ∈ S.s j), ds v j = makeJets (makeOptic ((S.shop j).input v h))

/-- Interpolation with the jet link. -/
class FoundryAPI : Prop where
  build :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI]
      {K P : GField} (r : Restr.Request K P), r.Valid →
        ∀ (S : Stock P) {L} (m : S.Limit L),
          ∃ (A : Layer r L) (ds : S.JetSeq),
            A.press.Law ∧ A.press.Price c ∧ S.WithJets ds ∧ A.Agrees m ds

theorem FoundryAPI.basic [FoundryAPI] : BasicFoundryAPI := by
  obtain ⟨c, hc, h⟩ := FoundryAPI.build
  refine ⟨c, hc, ?_⟩
  intro _ _ _ K P r hr S L m
  obtain ⟨A, _, hl, hp, _⟩ := h r hr S m
  exact ⟨A, hl, hp⟩

namespace Stock

theorem exists_withJets : ∃ ds, S.WithJets ds := by
  classical
  refine ⟨fun v j => if h : v ∈ S.s j then makeJets (makeOptic ((S.shop j).input v h))
    else Classical.ofNonempty, ?_⟩
  intro v j h
  exact dite_eq_left h

variable [InputAPI] [OpticAPI]

theorem WithJets.built {S : Stock P} {ds : S.JetSeq} (hd : S.WithJets ds) (v) :
    ∀ᶠ j in U.f, Jets.Built .base (ds v j) := by
  filter_upwards [S.exh v] with j hj
  have := (OpticAPI.base ((S.shop j).input v hj) ((S.shop j).rated v hj)).ok
  rw [hd v j hj]
  exact .mk _

theorem WithJets.physical [Jets.Entry] {S : Stock P} {ds : S.JetSeq}
    (hd : S.WithJets ds) (v) :
    ∀ᶠ j in U.f, ∃ h : v ∈ S.s j,
      Jets.Physical (makeOptic ((S.shop j).input v h)) (ds v j) := by
  filter_upwards [S.exh v] with j hj
  have := (OpticAPI.base ((S.shop j).input v hj) ((S.shop j).rated v hj)).ok
  rw [hd v j hj]
  exact ⟨hj, Jets.Entry.physical _⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_zoomJets [Jets.Entry] (v) (Z : (j : ℕ) → Zoom (S.loc v j)) :
    ∃ zs : (j : ℕ) → Jets (Z j).geo v.p,
      (∀ᶠ j in U.f, ∃ h : v ∈ S.s j,
        Jets.Physical (zoomOptic ((S.shop j).input v h) (Z j)) (zs j)) ∧
      ∀ᶠ j in U.f, Jets.Built .zoom (zs j) := by
  classical
  let zs (j : ℕ) : Jets (Z j).geo v.p :=
    if h : v ∈ S.s j then makeJets (zoomOptic ((S.shop j).input v h) (Z j))
    else Classical.ofNonempty
  refine ⟨zs, eventually_and.mp ?_⟩
  filter_upwards [S.exh v] with j hj
  have := (OpticAPI.zoom ((S.shop j).input v hj) ((S.shop j).rated v hj) (Z j)).ok
  simp only [zs, dite_eq_left hj]
  exact ⟨⟨hj, Jets.Entry.physical _⟩, .mk _⟩

end Stock
end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
