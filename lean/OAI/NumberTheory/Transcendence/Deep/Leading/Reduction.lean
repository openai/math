module

public import OAI.NumberTheory.Transcendence.Deep.Artin.Cross
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Tensor
public import OAI.NumberTheory.Transcendence.Deep.Leading.Spot
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-!
# Étale side of the leading-term construction

Specialize étale cohomology over BDPlus to complex Betti cohomology
via a residue map and the Betti-to-étale comparison.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Leading
open Cell hiding X
open Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "k" => Qpbar p
local notation "pt" => Sp.pt (place p)
local notation "R" => BDPlus p

variable (X Y : Cell (SchFT (Qpbar p))) (i j n : ℤ)

abbrev Fib := R ⊗[ℚ_[p]] X.ET p i

variable {X Y} in
abbrev Fib.pull (f : X ⟶ Y) : Fib Y i →ₗ[R] Fib X i :=
  (pullETX (SFT.forget _) p i f).baseChange _

variable {j n}
variable {i} in
abbrev Fib.shift (h : n+j=i) : Fib (X.shift n) i →ₗ[R] Fib X j :=
  (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _

variable {i X Y} in
abbrev Fib.pair (h : i+j=n) : Fib X i →ₗ[R] Fib Y j →ₗ[R] Fib (X⊗Y) n :=
  tensorPair R (crossET p h)

def originate (x : X.HB pt ℚ i) : Fib X i :=
  1 ⊗ₜ[ℚ_[p]] X.BET pt p i x

variable [ArtinKit]

lemma orig_bc : IsBC (algebraMap ℚ R) (originate X i) :=
  ((IsBC.tensor ℚ_[p] R _).comp (X.isBaseChange_BET pt p i).isBC).congr
    (Subsingleton.elim ..) (fun _ => rfl)

lemma cast_bc : IsBC ((π p).comp (algebraMap ℚ R)) (X.castB pt i ℚ ℂ) :=
  ((X.isBaseChange_castB pt i ℚ ℂ).isBC).congr (Subsingleton.elim ..) (fun _ => rfl)

/-- Specialization. -/
@[no_expose] def spec : Fib X i →ₛₗ[π p] X.HB pt ℂ i :=
  (orig_bc X i).liftₛₗ (π p) (cast_bc X i).linearMap

lemma spec_orig (x) : spec X i (originate X i x) = X.castB pt i ℚ ℂ x :=
  (orig_bc X i).liftₛₗ_apply (π p) (cast_bc X i).linearMap x

lemma spec_bc : IsBC (π p) (spec X i) :=
  (orig_bc X i).of_comp _ ((cast_bc X i).congr rfl (fun x => (spec_orig X i x).symm))

variable {X Y i}

lemma orig_pull (f : X ⟶ Y) (x) :
    Fib.pull i f (originate Y i x) = originate X i (pullB pt ℚ i f x) := by
  rw [Fib.pull,originate,originate,LinearMap.baseChange_tmul,BET_pullB]

lemma orig_shift (h : n+j=i) (x) :
    Fib.shift X h (originate (X.shift n) i x) =
      originate X j (X.shiftB pt ℚ h x) := by
  rw [Fib.shift,originate,originate,LinearMap.baseChange_tmul,BET_shiftB]
  rfl

lemma orig_pair (h : i+j=n) (x y) :
    Fib.pair h (originate X i x) (originate Y j y) =
      originate (X⊗Y) n (crossB pt ℚ h x y) := by
  rw [Fib.pair,originate,originate,originate,tensorPair_tmul,one_mul,BET_crossB]

lemma spec_pull (f : X ⟶ Y) (x : Fib Y i) :
    pullB pt ℂ i f (spec Y i x) = spec X i (Fib.pull i f x) := by
  induction x using (orig_bc Y i).induction with
  | add => simp [*]
  | smul a x =>
    rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,orig_pull,spec_orig,spec_orig,
      castB_apply,castB_apply]
    unfold pullB
    rw [postS_pullS]

lemma spec_shift (h : n+j=i) (x : Fib (X.shift n) i) :
    X.shiftB pt ℂ h (spec (X.shift n) i x) = spec X j (Fib.shift X h x) := by
  induction x using (orig_bc _ _).induction with
  | add => simp [*]
  | smul a x =>
    rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,orig_shift,spec_orig,spec_orig,
      castB_apply,castB_apply]
    unfold shiftB
    rw [shiftS_postS]

lemma spec_pair (h : i+j=n) (x : Fib X i) (y : Fib Y j) :
    crossB pt ℂ h (spec X i x) (spec Y j y) =
      spec (X⊗Y) n (Fib.pair h x y) := by
  induction x using (orig_bc X i).induction with
  | add => simp [*]
  | smul a x =>
    induction y using (orig_bc Y j).induction with
    | add => simp only [map_add, *]
    | smul b y =>
      simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,orig_pair,spec_orig,castB_crossB]

lemma fib_finite : Module.Finite R (Fib X i) :=
  (orig_bc X i).finite

lemma spec_et_ne {x : X.ET p i} (hx : x ≠ 0) :
    spec X i (1 ⊗ₜ[ℚ_[p]] x) ≠ 0 := by
  let b := Module.Free.chooseBasis ℚ_[p] (X.ET p i)
  intro hz
  apply hx
  apply b.repr.injective
  rw [map_zero]
  ext a
  let τ := (π p).comp (algebraMap ℚ_[p] R)
  obtain ⟨f,hf⟩ := ((spec_bc X i).comp (IsBC.tensor ..)).exists_lift
    (τ.toSemilinearMap.comp (b.coord a))
  change b.coord a x = 0
  apply τ.injective
  have he : f (spec X i (1 ⊗ₜ[ℚ_[p]] x)) = _ := hf x
  rw [hz,map_zero] at he
  rw [map_zero]
  exact he.symm

end OAI.NumberTheory.Transcendence.Deep.Leading
