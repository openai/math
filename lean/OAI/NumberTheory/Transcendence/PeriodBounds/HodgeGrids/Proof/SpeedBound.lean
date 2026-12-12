module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Tests
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.SignDiamond

/-!
# Uniform orbit speed bounds via innerLabels

compare `SweepEstimates.Cool` among others, also using
earlier estimates from the Vector work.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open Filter LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-! ### Rates -/

namespace ThermalInput

/-- Absorb a factor. -/
def boost (D c : ℝ) := |D| + c

/-- Exponent to also cover diagonal pairs. -/
def plus (r : GridRateBounds) (c : ℝ) := max (boost r.fee 0) c

/-- Orbit exponent given a shear exponent. -/
def maxSpeed (r : GridRateBounds) (c : ℝ) (n : ℕ) := boost (2 * |r.orbit n|) |c|

variable {k : ℝ}

lemma earn (hk : 1 ≤ k) (D c : ℝ) :
    D * Real.exp (c * k) ≤ Real.exp (boost D c * k) := by
  rw [boost, add_mul, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (le_abs_self D).trans ((le_mul_of_one_le_right (abs_nonneg D) hk).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

end ThermalInput

open ThermalInput

section

variable [Digit]
variable {P : PairGauge} {r : GridRateBounds} {t : Therm} {c : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Vec.MoreSpeed]

section

variable {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ}

def ReadyGroup (k c : ℝ) (x : I → Site A t) :=
  (∀ i, Ready (x i)) ∧ ∀ i j, ShearBound (x i) (x j) (Real.exp (c * k))

lemma HodgeGridConstruction.ready (a : HodgeGridConstruction P A t r) (hk : 1 ≤ k) {x : I → Site A t}
    (hx : ∀ i, Ready (x i)) (v : OrbitBound (StateSpace.cfamily x) (Real.exp (c * k))) :
    ReadyGroup k (plus r c) x := by
  have hn := zero_le_one.trans hk
  refine ⟨hx, fun i j => ?_⟩
  obtain rfl|ne := eq_or_ne i j
  · refine Vec.MoreSpeed.atA.shear_mono (a.shear_self (hx i)) ?_
    have price : r.fee ≤ Real.exp (boost r.fee 0 * k) := by simpa using earn hk r.fee 0
    exact price.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) hn))
  · exact Vec.MoreSpeed.atA.shear_mono (a.shear hx v ne)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hn))

variable {S : Type} {x : S → Site A t}

lemma HodgeGridConstruction.select (a : HodgeGridConstruction P A t r) (hk : 1 ≤ k)
    (h : ReadyGroup k c x) (g : J → S) :
    OrbitBound (StateSpace.cfamily (x ∘ g)) (Real.exp (maxSpeed r c (Nat.card J) * k)) := by
  refine Vec.MoreSpeed.atA.orbitMono
    (a.orbit (fun i => h.1 (g i)) (Real.exp_pos _).le (fun i j => h.2 (g i) (g j))) ?_
  apply le_trans _ (earn hk _ _)
  rw [mul_right_comm 2, mul_comm (2 * _)]
  refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
  rw [two_mul]
  have hn := zero_le_one.trans hk
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hn))
    (Real.one_le_exp (by positivity))

lemma HodgeGridConstruction.pairLip (a : HodgeGridConstruction P A t r) (hk : 1 ≤ k) (h : ReadyGroup k c x)
    (i j : S) :
    PairLip (x i) (x j) := by
  have v := a.select hk h (pick i j)
  rw [show x ∘ pick i j = pick (x i) (x j) from funext (by rintro (_|_) <;> rfl)] at v
  exact ⟨_,v⟩

end

section

variable {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U} {S : Type}

def ReadyAlong (K : LogScale B.U) (c : ℝ) (f : S → ComplexBandFamily B t Unit) :=
  ∀ᶠ i in B.U, ReadyGroup (K.height i) c (fun j => f j i)

lemma Across.ready (a : Across P B t r) {f : I → ComplexBandFamily B t Unit}
    (hf : ∀ j, (f j).Good) (v : (BandFamily.cfamily f).Speed K c) :
    ReadyAlong K (plus r c) f := by
  filter_upwards [eventually_all.mpr (fun j => (hf j).ready), v,
    K.grows.eventually (eventually_ge_atTop 1)] with i hi vi le
  exact (a i).ready le hi vi

variable {f : S → ComplexBandFamily B t Unit}

lemma Across.select (a : Across P B t r) (h : ReadyAlong K c f) (g : J → S) :
    (BandFamily.cfamily (f ∘ g)).Speed K (maxSpeed r c (Nat.card J)) := by
  filter_upwards [K.grows.eventually (eventually_ge_atTop 1), h] with i hk hf
  exact (a i).select hk hf g

lemma Across.pairLip (a : Across P B t r) (h : ReadyAlong K c f) (i j : S) :
    ∀ᶠ k in B.U, PairLip (f i k) (f j k) := by
  filter_upwards [K.grows.eventually (eventually_ge_atTop 1), h] with k hk hf
  exact (a k).pairLip hk hf i j

lemma Across.trine (a : Across P B t r) (h : ReadyAlong K c f) (i j k : S) :
    JointLocality K (f i) (f j) (f k) :=
  ⟨_, by
    rw [show ![f i,f j,f k] = f ∘ ![i,j,k] from funext (fun z => by fin_cases z <;> rfl)]
    exact a.select h _⟩

lemma Across.selection [FullBandLaws] (a : Across P B t r) (K) :
    SelectionAt B t K where
  select _ hf v g :=
    v.elim (fun _ h => ⟨_, a.select (a.ready hf h) g⟩)
  swap hx hy hz v := v.elim fun _ h =>
    a.trine (a.ready (by intro i; fin_cases i; exact hx; exact hy; exact hz) h) 0 2 1
  symmetry {_} {x y z} h := {
    sq := by rw [add_comm, FullBand.sq_comm z]; exact h.sq
    restriction := fun q p => by
      rw [inf_comm, sup_comm, add_comm, Obj.sq_comm]
      exact h.restriction p q
  }

end
end

theorem Selection.of_prerequisites [FullBandLaws] [Vec.MoreSpeed] [Vec.Meter]
    (forged : Vec.OrbitRateBound) : Selection where
  main B _ _ t K := by
    obtain ⟨_,ac⟩ := forged.across t.width
    exact (ac B Vec.Meter.canonical le_rfl).selection K
  boundary x y h := (StateSpace.continuous_graphValue x y).comp h.circle

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
