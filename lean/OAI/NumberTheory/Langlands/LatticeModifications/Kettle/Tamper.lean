module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster

/-!
Aprons, stabilizers and volumes for twins.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle

open Topology.Langlands
open AG Space Wall


open _root_.MeasureTheory
attribute [local instance_reducible] Roster.duo

section
variable {R : Roster} {S : Shape R} (b : Wall.Badge S R.home)

theorem coast_twin (i) : b.twin.coast i = b.coast i.2 := rfl

theorem mem_stab (j) :
    j ∈ b.stabilizer ↔ ∀ i, j i ∈ R.toGround.radioStab (b.coast i) := by
  rw [← b.coast_stab]
  rfl

theorem radio_isCO (h : IsCO b.stabilizer) (i) :
    IsCO (R.toGround.radioStab (b.coast i)) := by
  have e : (fun j : R.JAll => j i) '' b.stabilizer =
      R.toGround.radioStab (b.coast i) := by
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_stab b j).mp hj i
    · intro hx
      refine ⟨Pi.mulSingle i x, (mem_stab ..).mpr ?_, Pi.mulSingle_eq_same ..⟩
      intro k
      by_cases h : k = i
      · subst k; rw [Pi.mulSingle_eq_same]; exact hx
      · rw [Pi.mulSingle_eq_of_ne h]
        exact Subgroup.one_mem _
  constructor
  · rw [← e]
    exact h.isCompact.image (continuous_apply _)
  · rw [← e]
    exact isOpenMap_eval _ _ h.isOpen

theorem haar_pi [R.Valid] :
    R.Haar.real b.stabilizer =
      ∏ i, R.toGround.Haar.real (R.toGround.radioStab (b.coast i)) := by
  have e : (b.stabilizer : Set _) = Set.univ.pi (fun i =>
      (R.toGround.radioStab (b.coast i) : Set R.J)) := by ext; simp [mem_stab, Set.mem_pi]
  simp only [Measure.real, e, Roster.Haar, Measure.pi_pi, ENNReal.toReal_prod]

theorem haar_twin [R.Valid] :
    R.duo.Haar.real b.twin.stabilizer = R.Haar.real b.stabilizer ^ 2 := by
  rw [haar_pi, haar_pi]
  let f i := R.toGround.Haar.real (R.toGround.radioStab (b.coast i))
  change ∏ i : Bool × R.I, f i.2 = (∏ i, f i)^2
  simp [Fintype.prod_prod_type, pow_two]

theorem dim_duo (S : Shape R) : S.duo.dim = S.dim + S.dim := by
  let f i := (S.profile i).totalDim
  change ∑ i : Bool × R.I, f i.2 = (∑ i, f i) + ∑ i, f i
  simp [Fintype.sum_prod_type, two_mul]
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
variable {s : Shape (l.roster Unit)}
    (b : Wall.Badge s (l.roster Unit).home)

def tamper : Subgroup l.ground.J := l.ground.radioStab (b.coast ())

theorem isCO (h : IsCO b.stabilizer) : IsCO (tamper b) := radio_isCO b h ()

theorem haar [l.ground.Valid] :
    (l.roster Unit).Haar.real b.stabilizer = l.ground.Haar.real (tamper b) := by
  let : (l.roster Unit).Valid := ‹l.ground.Valid›
  rw [haar_pi]
  exact Fintype.prod_unique (fun i : Unit => l.ground.Haar.real (l.ground.radioStab (b.coast i)))

theorem mem_twin (j) :
    j ∈ b.twin.stabilizer ↔ ∀ i, j (i,()) ∈ tamper b := by
  rw [mem_stab]
  exact ⟨fun h i => h (i,()), fun h i => h i.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
