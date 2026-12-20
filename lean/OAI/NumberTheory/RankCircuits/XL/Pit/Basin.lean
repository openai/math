module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

abbrev Line (p : Nat.Primes) := G p → F p
abbrev Sheet (p : Nat.Primes) := G p → G p → F p

/-- B (vertical) cup A (horizontal). -/
def cup : Line p →ₗ[F p] Line p →ₗ[F p] Sheet p where
  toFun B :=
    { toFun := fun A g h => B g * A h
      map_add' := fun _ _ => funext₂ fun _ _ => mul_add ..
      map_smul' := fun _ _ => funext₂ fun _ _ => mul_left_comm .. }
  map_add' _ _ := LinearMap.ext fun _ => funext₂ fun _ _ => add_mul ..
  map_smul' _ _ := LinearMap.ext fun _ => funext₂ fun _ _ => mul_assoc ..

lemma cup_val (B A : Line p) (g h) : cup B A g h = B g * A h := rfl

/-- A (horizontal) cup B (vertical). -/
def cap (A B : Line p) : Sheet p := fun g h => A g * ω p g * B h

def delta (u : Line p) : Sheet p := fun g h => u (g*h) - u g - ω p g * u h

def basin (p : Nat.Primes) : Submodule (F p) (Sheet p) where
  carrier := {w | ∃ u, Continuous u ∧ delta u = w}
  zero_mem' := ⟨0,continuous_const,funext₂ fun _ _ => by simp [delta]⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,hu.add hv,by funext g h; simp only [delta,Pi.add_apply]; ring⟩
  smul_mem' := by
    rintro c _ ⟨u,hu,rfl⟩
    exact ⟨c • u,continuous_const.mul hu,
      by funext g h; simp only [delta,Pi.smul_apply,smul_eq_mul]; ring⟩

lemma cup_cap {B A : Line p} (hB : Tip (ω p) B) (hA : Tip 1 A) :
    cup B A + cap A B ∈ basin p := by
  refine ⟨fun g => A g * B g,hA.cont.mul hB.cont,?_⟩
  funext g h
  rw [delta,hA.plain,hB.law,Pi.add_apply,Pi.add_apply,cup_val,cap]
  ring

end OAI.NumberTheory.RankCircuits.XL.Pit
