module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swept
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.StationRoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves

/-!
# The sweep at a station

Adapter reducing the cost on a pose coupon to the strum fee of its rolled jobs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands

open Rates Lab

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {I : Type*}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable (r : Station I l y) (D : Vox R p C) (P : Reserve) (A : Badges) (i : I)

/-- Leaf jobs at a station. -/
abbrev jobs : r.threads P A i → LeafJob S.chassis :=
  (r.roll A P i).job S.chassis

omit [GenericKit] in
lemma jobs_fast {r : Station I l y} {U : UFrame I} {A : Badges} (hr : r.Valid U A)
    (P : I → Reserve) :
    FastJobs U (fun i => r.jobs (P i) A i) :=
  hr.fastJobs S.chassis P

omit [GenericKit] in
lemma jobs_mass :
    ∏ t, (r.jobs P A i t).mass = P.mass A (r.micro i) * (r.s i).weight A :=
  (r.roll A P i).prod_mass S.chassis

omit [GenericKit] in
lemma jobs_score (t : r.threads P A i) :
    (r.jobs P A i t).score = r.pitch P A i t := by
  rcases t with ⟨b,j,hj⟩; cases j <;> rfl

lemma jobs_strum (x : r.poses A i) :
    strum D (r.jobs P A i) (r.staves R P A i) (r.route P A i x) = r.cut D P A i x :=
  by
    rw [strum, cut_eq]
    refine congrArg (D.weave.weave (r.staves R P A i)) (funext fun t => ?_)
    rw [LeafJob.cut,jobs_score]

variable (W : ℝ) (b : Sb (win W (r.bundle D P A i)))

abbrev strumCost : Routes (r.jobs P A i) p → ℝ → ℝ :=
  strumFee D (r.jobs P A i) (r.staves R P A i) W b

lemma strumCost_eq (x : r.poses A i) (s : ℝ) :
    r.strumCost D P A i W b (r.route P A i x) s =
      gap (genTail W s (r.cut D P A i x)) b / (P.mass A (r.micro i) * (r.s i).weight A) := by
  rw [strumCost,strumFee,jobs_strum,jobs_mass]

lemma jobSweep {H α c₀ ε : ℝ} (h : Swept D (r.jobs P A i) α c₀ ε)
    (hH : 0 < H) (hW : H ≤ W) :
    Sweeps (r.jobs P A i) p H α c₀ ε (r.strumCost D P A i W b) :=
  h _ (r.staves R P A i) H W hH hW b

end OAI.NumberTheory.Langlands.LatticeModifications.Station
