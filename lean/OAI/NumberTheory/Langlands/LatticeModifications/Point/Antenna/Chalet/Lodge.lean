module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Shoulder

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet

open Wall Drift _root_.Filter MGL Supply

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    {a : Antenna S B hub f t} [VelocityKit.{0}]
    {c : a.Chalet}

public lemma rink {race : c.Race} (team : c.Team race)
    (covers : Drift.Covers a.l)
    (reads : Reads c.cove c.foot) :
    ∃ (d : ℝ), 0 < d ∧ ∃ n : ℕ, ∃ K, IsCompact K ∧
      ∀ᶠ x in atTop, ∃ R, c.Neat race n K d x R := by
  classical
  let mark (y) := if y = c.cove then some c.foot else none
  have ok (y) : ∀ f ∈ mark y, Reads y f := by
    by_cases e : y = c.cove
    · simpa [mark,e] using reads
    · simp [mark,e]
  obtain ⟨d,pos,covers⟩ := covers
  obtain ⟨n,_,go⟩ := covers _ race
  obtain ⟨K,compact,go⟩ := go mark fun y _ => ok y
  refine ⟨d,pos,n,K,compact,(cuspy_top.eventually go).mono ?_⟩
  rintro x ⟨R,V,space,few,roof,inc⟩
  exact ⟨R,⟨V,space⟩,(inc _ team.cove).1 _ (by simp [mark]),few,roof,
    fun y hy => (inc y hy).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet
