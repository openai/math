module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.ComplexTensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Monodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkLimit

/-!
# Heat on a row: splitting

*Arithmetic estimates* §G5. Following `IteratedPeriods.MaxwellFactorization` for phase splitting
(also draws on earlier PeriodRelations work); adapt the two-point Hadamard/DFT trick,
here using the adjoint of the unitary Cayley matrix. Work directly after
taking heat limits; no need for localization or splitting in the intermediate
walks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Vec Matrix
open scoped MatrixGroups UpperHalfPlane Kronecker
open scoped Kinetic

/-! ## The sign criterion for splitting -/

namespace Sign

variable {ι κ : Type}
local notation "J" => (ι ⊕ κ)

def val : J → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def digit (a : Bool) (i : J) : ℂ := bif a then val i else 1
private def toggle (a : Bool) (i : J) : Bool := Sum.elim (fun _ => a) (fun _ => !a) i

local notation "signal" => diagonal (fun p : Bool × J => digit (Prod.fst p) (Prod.snd p))
local notation "shuffle" =>
  Matrix.submatrix (1 : Matrix _ _ ℂ) (Equiv.symm (StateSpace.swapRight ι κ)) id
local notation "comb" => mixMatrix J (star cayley)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma change_bit (a b : Bool) (i : J) :
    star cayley (toggle a i) b = star cayley a b * digit b i := by
  cases i with
  | inl _ => cases b <;> exact (mul_one _).symm
  | inr _ =>
    cases a <;> cases b <;>
      simp [toggle, digit, val, cayley, twoByTwo]

private lemma change_table : shuffle * comb = comb * signal := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  rw [mul_diagonal, Matrix.mul_apply]
  simp only [submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have sw : (StateSpace.swapRight ι κ).symm (a,i) = (toggle a i, i) := by
    cases a <;> cases i <;> rfl
  rw [sw, mixMatrix_eq]
  simp only [kroneckerMap_apply, Matrix.one_apply]
  split
  · subst j; simpa using change_bit a b i
  · simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma digit_ne (a : Bool) (i : J) : digit a i ≠ 0 := by
  cases a <;> cases i <;> simp [digit, val]

variable [Digit] [StateLaws] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

/-- Maxwell + sign invariance on the second block implies splitting. -/
lemma split [Mission] {x : ComplexState A t J} (hx : x.Maxwell)
    (h : x.label (diagonal val) = x) :
    x = x.cgradeQ.ctensor x.cgradeK := by
  let y := x.cpower Bool
  have hh : y.label signal = y := by
    have rwSignal : signal =
        (blockDiagonal (fun a => diagonal (digit a))).submatrix Prod.swap Prod.swap := by
      ext ⟨a,i⟩ ⟨b,j⟩ : 1
      simp only [diagonal_apply, submatrix_apply, blockDiagonal_apply, Prod.swap_prod_mk,
        Prod.mk.injEq, ite_and]
    dsimp only [y, StateSpace.cpower]
    rw [rwSignal, StateSpace.label_cpile]
    · apply congrArg StateSpace.cpile
      funext a
      cases a
      · change x.label (diagonal (fun _ => 1)) = x
        rw [diagonal_one, StateSpace.label_one]
      · exact h
    · intro a
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => digit_ne _ _
  have hc := Mission.rotation.cayley_unitary
  have square : star (star cayley) * star cayley = 1 := by
    rw [star_star]
    exact mul_eq_one_comm.mp hc
  have fixY : y.label comb = y := hx _ square
  have dComb : (comb).det ≠ 0 := by
    rw [mixMatrix_eq, det_kronecker, det_one, one_pow, mul_one]
    refine pow_ne_zero _ (left_ne_zero_of_mul (b := cayley.det) ?_)
    rw [← det_mul (star cayley) cayley, hc, det_one]
    exact one_ne_zero
  have dSignal : (signal).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => digit_ne _ _
  have dShuffle : (shuffle).det ≠ 0 := by
    have : (shuffle * comb).det ≠ 0 := by
      rw [change_table, det_mul]
      exact mul_ne_zero dComb dSignal
    rw [det_mul] at this
    exact left_ne_zero_of_mul this
  apply StateSpace.csplit_swap
  rw [← StateSpace.label_perm]
  calc
    y.label shuffle = (y.label comb).label shuffle := by rw [fixY]
    _ = y := by
      rw [← StateSpace.label_mul dShuffle dComb, change_table, StateSpace.label_mul dComb dSignal,
        hh, fixY]

end Sign

local notation "i₀" => UpperHalfPlane.I

lemma det_wireRot [Mission] (g : SL(2,ℝ)) : (wireRot g).det ≠ 0 :=
  (Mission.rotation.wire_mem g).1.trans_ne one_ne_zero

section Phase

variable [Digit] [StateLaws] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

def ports : Bool ≃ Unit ⊕ Unit := Equiv.boolEquivPUnitSumPUnit

lemma creindex_pair (a b : ComplexState A t Unit) :
    (pair a b).creindex ports = a.ctensor b := by
  rw [pair, StateSpace.creindex_cfamily, StateSpace.cfamily_sum, StateSpace.cfamily_unit, StateSpace.cfamily_unit]
  rfl

lemma maxwell_pair {a b : ComplexState A t Unit} (ha : a.Maxwell) (hb : b.Maxwell) :
    (pair a b).Maxwell := by
  rw [← StateSpace.creindex_symm ports (pair a b), creindex_pair]
  exact StateSpace.Maxwell_creindex (ha.ctensor hb) _

/-- Splitting at the base point given invariance under its stabilizer. -/
lemma fracture [Mission] {x : ComplexState A t Bool} (hx : x.Maxwell)
    (h : ∀ g : SL(2,ℝ), g • i₀ = i₀ → x.wire (wireRot g) = x) :
    ∃ a b : ComplexState A t Unit, a.Maxwell ∧ b.Maxwell ∧ x = pair a b := by
  let f i := Sign.val (ports i)
  let D := diagonal f
  have dD : D.det ≠ 0 := by
    rw [det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    rintro (_|_) -
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have f0 : f false = 1 := rfl
  have f1 : f true = -1 := rfl
  have self : x.wire D = x := by
    obtain ⟨g, hg, mat⟩ := Mission.rotation.phase Complex.I Complex.norm_I
    have fact : -Complex.I • (1 : Two) * wireRot g = D := by
      rw [smul_mul_assoc, one_mul, mat]
      ext (_|_) (_|_) : 1 <;> simp [twoByTwo, D, f0, f1]
    have dnz : (-Complex.I • (1 : Two)).det ≠ 0 := by
      rw [det_smul, det_one, mul_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    rw [← fact, StateSpace.wire_mul dnz (det_wireRot g), h g hg,
      hx.wire_scalar (neg_ne_zero.mpr Complex.I_ne_zero)]
    simp only [norm_neg, Complex.norm_I, Real.log_one, neg_zero, StateSpace.dial_zero]
  have indexed := StateSpace.wire_creindex dD ports x
  have mat : Matrix.reindex ports ports D = diagonal Sign.val := by
    change D.submatrix _ _ = _
    rw [submatrix_diagonal_equiv]
    simp only [Function.comp_def, f, Equiv.apply_symm_apply]
  let y := x.creindex ports
  have hy : y.Maxwell := hx.creindex _
  refine ⟨_, _, hy.cgradeQ, hy.cgradeK, ?_⟩
  apply (StateSpace.isometry_creindex ports).injective
  rw [creindex_pair]
  apply Sign.split hy
  rw [mat, self, StateSpace.wire_eq_label] at indexed
  have inv : (diagonal (Sign.val (ι := Unit) (κ := Unit)))⁻¹ = diagonal Sign.val := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    apply congrArg diagonal
    funext i
    cases i <;> simp [Sign.val]
  rwa [inv, diagonal_transpose] at indexed

end Phase

/-! ## Heating a single row -/

open SurfaceMetric SurfaceEnergy Heat

/-- Solver inputs for heating a row. -/
class Stoker : Prop where
  kinetic : Kinetic
  vec : Mission
  pricing : StateCosts
  steam : CuspComparison.MonodromyFlowLaws
  triad : Triad
  stove : Stove.{1}
  transfer : Functorial.{1,1}
  hiker : DiskWalkLaws.{1}

theorem rowSplitting_holds : Kinetic → Mission → StateCosts → CuspComparison.MonodromyFlowLaws → Triad →
    Stove.{1} → Functorial.{1,1} → DiskWalkLaws.{1} → Stoker :=
  fun a b c d e f g h => ⟨a,b,c,d,e,f,g,h⟩

namespace Stoker

attribute [scoped instance] kinetic vec pricing steam triad stove transfer hiker

end Stoker

open scoped Stoker

variable [Digit] [Stoker] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}

section Heat
variable {a b : ComplexState A t Unit}

lemma disk_lip (h : Arc a b) : ∃ C, LipschitzWith C (disk a b) :=
  h.2.2.elim fun _ bd => ⟨_, (Mission.facts.bound h.1 h.2.1 bd).2⟩

lemma disk_heat (h : Arc a b) (R : LevelThreeModel) : StateSpace.AdmissibleBalancedField R (disk a b) :=
  StateSpace.Balanced.heated (Mission.facts.disk_smul h.1 h.2.1)
    ((Mission.facts.diskLip h.1 h.2.1).1 h.2.2) R

lemma pair_lit (h : Arc a b) : Lit (k := .hyp) (pairDisk a b) := by
  obtain ⟨R⟩ := Triad.reef
  have H := disk_heat h R
  have d := Mission.rotation.toF_det
  have d' : toF⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero d
  have : StateSpace.act toF⁻¹ ∘ disk a b = pairDisk a b := by
    funext z
    rw [Function.comp_apply, disk, ← StateSpace.act_mul d' d, toF.nonsing_inv_mul (isUnit_iff_ne_zero.mpr d),
      StateSpace.act_one]
  rw [← this]
  exact (Functorial.post (Stove.ready H.ready H.admissible).toLit (StateSpace.wMap_act d')).1

variable {s : ℝ}

lemma simulator (h : Arc a b) (hs : 0 ≤ s) (z : ℍ) :
    StateSpace.simmer (disk a b) s z = (StateSpace.simmer (pairDisk a b) s z).act toF :=
  congr_fun ((Functorial.post (pair_lit h) (StateSpace.wMap_act Mission.rotation.toF_det)).2 _ hs) z

lemma simulation_exists (h : Arc a b) (hs : 0 ≤ s) :
    ∃ a' b' : ComplexState A t Unit, a'.Maxwell ∧ b'.Maxwell ∧
      StateSpace.simmer (disk a b) s = disk a' b' := by
  obtain ⟨R⟩ := Triad.reef
  have bal := ((disk_heat h R).simmers hs).balanced
  let x := StateSpace.simmer (pairDisk a b) s i₀
  have max : x.Maxwell := by
    refine (DiskWalkLaws.facts ..).flow_mem (pair_lit h) StateSpace.isClosed_Maxwell StateSpace.wClosed_Maxwell ?_ hs i₀
    intro z
    exact StateSpace.Maxwell_wire (maxwell_pair h.1 h.2.1) (det_wireRot _)
  have d := Mission.rotation.toF_det
  obtain ⟨a', b', ha, hb, hh⟩ := fracture max (fun g hg => by
    have rhs := bal g i₀
    rw [hg, simulator h hs] at rhs
    apply (StateSpace.isometry_act d).injective
    rw [← Mission.facts.label, ← StateSpace.act_mul d (Mission.rotation.label_det g),
      Mission.rotation.intertwine, StateSpace.act_mul (by simp) d]
    exact rhs.symm)
  refine ⟨a', b', ha, hb, Mission.facts.disk_unique bal ?_⟩
  rw [simulator h hs, ← hh]

end Heat

omit [Digit] [Stoker] in
lemma warm_time {k : ℝ} (hk : 1 ≤ k) : 0 ≤ CuspComparison.shallow k := by
  have := Real.log_nonneg hk
  unfold CuspComparison.shallow
  exact mul_nonneg (by linarith) (by positivity)

variable {k : ℝ} {x : Row A}

lemma identifies (hk : 1 ≤ k) (h : Arc x.1 x.2) :
    let y := heated k x
    Arc y.1 y.2 ∧
      StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) = disk y.1 y.2 ∧
      StateSpace.simmer (pairDisk x.1 x.2) (CuspComparison.shallow k) = pairDisk y.1 y.2 := by
  intro y
  have witness : y.1.Maxwell ∧ y.2.Maxwell ∧
      StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) = disk y.1 y.2 := by
    obtain ⟨a,b,H⟩ := simulation_exists h (warm_time hk)
    have e : ∃ z : Row A, z.1.Maxwell ∧ z.2.Maxwell ∧
        StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) = disk z.1 z.2 := ⟨(a,b), H⟩
    have := Classical.epsilon_spec e
    exact this
  obtain ⟨h₁, h₂, hheat⟩ := witness
  refine ⟨⟨h₁,h₂,(Mission.facts.diskLip h₁ h₂).2 ?_⟩, hheat, ?_⟩
  · rw [← hheat]
    obtain ⟨R⟩ := Triad.reef
    exact ((disk_heat h R).simmers (warm_time hk)).lip
  · funext z
    apply (StateSpace.isometry_act Mission.rotation.toF_det).injective
    rw [← simulator h (warm_time hk), hheat]
    rfl

lemma base (hk : 1 ≤ k) (h : Arc x.1 x.2) (y : Row A) :
    StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) i₀ =
      (pair y.1 y.2).act toF ↔ y = heated k x := by
  rw [(identifies hk h).2.1, Mission.facts.disk_I,
    (StateSpace.isometry_act Mission.rotation.toF_det).injective.eq_iff]
  exact eq_comm.trans Laws.domains.embedding.injective.eq_iff

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
