module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Normalize
public import OAI.NumberTheory.RankCircuits.XL.Auto.Center

/-!
# The positive-normalized determinant

Finite adeles to integral adelic units using class number one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Dpos

lemma exists_factor (g : GA) :
    ∃ z : ℚˣ × UnitHat, 0 < (z.1 : ℚ) ∧ ∀ q,
      fieldUnit q z.1 * kinUnit q (z.2 q) = (evG q g).det := by
  have h : ∀ᶠ q : Primes in cofinite, ‖((evG q g).det : ℚ_[q])‖ = 1 := by
    filter_upwards [g.eventually_integral] with q h
    exact ((mem_kin_range ..).mp h).2.2.2.2
  obtain ⟨r,hr,u,e⟩ := exists_rat_factor _ h
  exact ⟨(r,u),hr,e⟩

def factor (g : GA) := (exists_factor g).choose

lemma factor_pos (g : GA) : 0 < ((factor g).1 : ℚ) :=
  (exists_factor g).choose_spec.1

lemma factor_spec (g : GA) (q : Primes) :
    fieldUnit q (factor g).1 * kinUnit q ((factor g).2 q) = (evG q g).det :=
  (exists_factor g).choose_spec.2 q

lemma factor_eq (g : GA) (z : ℚˣ × UnitHat) (hz : 0 < (z.1 : ℚ))
    (h : ∀ q, fieldUnit q z.1 * kinUnit q (z.2 q) = (evG q g).det) :
    factor g = z := by
  obtain ⟨e,e'⟩ := rat_factor_unique (factor_pos g) hz
    (fun q => (factor_spec g q).trans (h q).symm)
  exact Prod.ext e e'

def factorHom : GA →* ℚˣ × UnitHat where
  toFun := factor
  map_one' := factor_eq _ _ (by simp) (by simp)
  map_mul' g h := by
    apply factor_eq _ _ (mul_pos (factor_pos g) (factor_pos h))
    intro q
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, factor_spec, factor_spec]

end Dpos

/-- The denominator (rational part) of determinant. -/
def drat : GA →* ℚˣ := (MonoidHom.fst ..).comp Dpos.factorHom

/-- Positive-normalized determinant, trivial on positive rational matrices. -/
def dpos : GA →* UnitHat := (MonoidHom.snd ..).comp Dpos.factorHom

lemma drat_pos (g : GA) : 0 < (drat g : ℚ) := Dpos.factor_pos g

lemma drat_mul_dpos (g : GA) (q : Primes) :
    fieldUnit q (drat g) * kinUnit q (dpos g q) = (evG q g).det :=
  Dpos.factor_spec g q

lemma drat_dpos_eq (g : GA) (r : ℚˣ) (hr : 0 < (r : ℚ)) (u : UnitHat)
    (h : ∀ q, fieldUnit q r * kinUnit q (u q) = (evG q g).det) :
    drat g = r ∧ dpos g = u :=
  Prod.ext_iff.mp (Dpos.factor_eq g (r,u) hr h)

lemma drat_dpos_congr {g h : GA} (e : ∀ q, (evG q g).det = (evG q h).det) :
    drat g = drat h ∧ dpos g = dpos h :=
  drat_dpos_eq g _ (drat_pos h) _ (fun q => by rw [drat_mul_dpos, e])

lemma drat_dpos_irat (x : QG) :
    drat (irat x) = x.m.det ∧ dpos (irat x) = 1 :=
  drat_dpos_eq _ _ x.pos 1 (by simp [fieldUnit])

@[simp] lemma drat_irat (x : QG) : drat (irat x) = x.m.det := (drat_dpos_irat x).1
@[simp] lemma dpos_irat (x : QG) : dpos (irat x) = 1 := (drat_dpos_irat x).2

lemma drat_dpos_ig (k : KA) :
    drat (ig k) = 1 ∧ dpos (ig k) = KA.det k :=
  drat_dpos_eq _ 1 (by simp) _ (by simp)

@[simp] lemma drat_ig (k : KA) : drat (ig k) = 1 := (drat_dpos_ig k).1
@[simp] lemma dpos_ig (k : KA) : dpos (ig k) = KA.det k := (drat_dpos_ig k).2

lemma dpos_surjective : Function.Surjective dpos :=
  fun u => ⟨ig (KA.diagA u), by simp⟩

lemma continuous_dpos : Continuous dpos := by
  apply continuous_of_continuousAt_one
  rw [← map_one ig, ContinuousAt, ← isOpenEmbedding_ig.map_nhds_eq, tendsto_map'_iff]
  simpa [Function.comp_def, ContinuousAt] using KA.continuous_det.continuousAt (x := 1)

@[simp] lemma drat_hereK (q : Primes) (k : Kq q) :
    drat (hereK q k) = 1 := by rw [← ig_single, drat_ig]

@[simp] lemma KA.det_single (q : Primes) (k : Kq q) :
    KA.det (KA.single q k) = Pi.mulSingle q k.det := by
  funext l
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h]

@[simp] lemma dpos_hereK (q : Primes) (k : Kq q) :
    dpos (hereK q k) = Pi.mulSingle q k.det := by rw [← ig_single, dpos_ig, KA.det_single]

lemma irat_scalar_center (z : ℚˣ) : irat (QG.scalar z) ∈ Subgroup.center GA := by
  rw [GA.mem_center]
  intro q
  rw [evG_irat, qrat_scalar]
  exact GL2.scalar_mem_center _

lemma GA.factor_center {g : GA} (h : g ∈ Subgroup.center GA) :
    ∃ z : ℚˣ, 0 < (z : ℚ) ∧ ∃ u,
      irat (QG.scalar z) * ig (KA.scalar u) = g := by
  rw [GA.mem_center] at h
  simp_rw [GL2.mem_center] at h
  choose x hx using h
  have : ∀ᶠ q : Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1 := by
    filter_upwards [g.eventually_integral] with q h
    rw [← hx] at h
    have e := ((mem_kin_range ..).mp h).2.2.2.2
    rw [GL2.det_scalar, Units.val_pow_eq_pow_val, norm_pow] at e
    nlinarith [norm_nonneg (x q : ℚ_[q])]
  obtain ⟨z,hz,u,e⟩ := exists_rat_factor x this
  refine ⟨z,hz,u,GA.ext (fun q => ?_)⟩
  rw [map_mul]
  simpa [fieldUnit] using (congrArg GL2.scalar (e q)).trans (hx q)

end OAI.NumberTheory.RankCircuits.XL.Auto
