module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SoundLevel
public import OAI.NumberTheory.Langlands.LatticeModifications.Native
import OAI.AlgebraicGeometry.Langlands.Berk.Levels

/-!
# Arc tests for a forecast inf
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Scope AlgebraicGeometry.Langlands.Berk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {n n₀ : ℕ} {a : v.Pose Z} {H ε : ℝ}
  {c : Camp v Z}

lemma Camp.Wind.majorant (wind : c.Wind) (f : Forecast v Z rain allowed w H P ε N)
    (cl : ClimateAt rain allowed ε n n₀ a)
    (good : c.Good P N) (hr : r ∈ Set.Icc 0 P) (g : X.Pt → c.D)
    (had : ∀ s, c.pose (g s) ∈ allowed)
    (lift : ∀ j, ∃ ξ, c.Accent X P r N (fun s => wind.go (g s) j) ξ) (t : X.Pt) :
    Rig.Majorant X (fun s => wind.shade f (g s)) t ((1+level w)*r) := by
  intro cv δ hd
  obtain ⟨j,hj⟩ := wind.approach f (g t) hd
  obtain ⟨ξ,acc⟩ := lift j
  obtain ⟨V,hV,herr⟩ := f.arc good X hr acc (fun s => by
    rw [wind.pose]; exact cl.remark (had s) _)
  have sl (s) := wind.shade_le f cl good (good.cost_le (hr.1.trans hr.2) w) (had s) j
  have err (s) := abs_le.mp ((herr s).trans (mul_le_of_le_one_left hr.1 cl.error.2))
  have bd (s) := abs_le.mp (acc.cost_le hr.1 w s)
  refine ⟨V, (hV cv).mono (fun _ h => Covered.mem_inner h), fun s => ?_, ?_⟩
  · linarith only [sl s, (err s).2, (bd s).2]
  · linarith only [hj, (err t).1, (bd t).1]

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
