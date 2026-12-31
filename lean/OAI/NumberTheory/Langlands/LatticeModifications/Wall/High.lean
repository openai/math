module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-! # High enough jet level -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter

variable {R : Roster} {S : Shape R}

/-- Assertions for all ordnances with sufficiently high level floor,
depending only on shape. -/
def Shape.ordHigh (S : Shape R) : Filter (Ordnance S) :=
  comap Ordnance.floor atTop

lemma Shape.eventually_ordHigh {P : Ordnance S → Prop} :
    (∀ᶠ A in S.ordHigh, P A) ↔ ∃ l, ∀ A, l ≤ A.floor → P A := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨l,hl⟩ := eventually_atTop.mp hs
    exact ⟨l,fun A hA => h (hl _ hA)⟩
  · rintro ⟨l,h⟩
    exact ⟨Set.Ici l,eventually_ge_atTop _,fun A hA => h A hA⟩

lemma Shape.eventually_ge (S : Shape R) (l) : ∀ᶠ A in S.ordHigh, l ≤ A.floor :=
  Shape.eventually_ordHigh.mpr ⟨l,fun _ h => h⟩

namespace Ordnance

def withFloor (A : Ordnance S) (l : ℕ) : Ordnance S := {A with floor := l}

lemma tendsto_withFloor (A : Ordnance S) :
    Tendsto A.withFloor atTop S.ordHigh := tendsto_comap_iff.mpr tendsto_id


lemma tendsto_floor (S : Shape R) :
    Tendsto floor S.ordHigh atTop := tendsto_comap

lemma eventually_rigs {p : Layer S → Prop}
    (h : ∀ᶠ l : ℕ in atTop, ∀ O : Layer S, O.level = l → O.Valid → p O) :
    ∀ᶠ A in S.ordHigh, ∀ X : A.Rig, p X.O := by
  obtain ⟨l,h⟩ := eventually_atTop.mp h
  exact (S.eventually_ge l).mono fun _ hl X =>
    h _ (hl.trans X.high) X.O rfl X.nice.layer

lemma eventually_pos (S : Shape R) :
    ∀ᶠ A in S.ordHigh, ∀ X : A.Rig, (1 : ℕ∞) ≤ X.O.level := by
  filter_upwards [S.eventually_ge 1] with _ hl X
  exact_mod_cast hl.trans X.high

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
