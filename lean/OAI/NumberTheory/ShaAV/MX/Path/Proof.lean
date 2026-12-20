module

public import OAI.NumberTheory.ShaAV.MX.Path.Kit
public import OAI.NumberTheory.ShaAV.Disc.Defs
import OAI.NumberTheory.ShaAV.MX.Path.AdmProof
import OAI.NumberTheory.ShaAV.MX.Path.Scalar
import OAI.NumberTheory.ShaAV.MX.Path.Center
import OAI.NumberTheory.ShaAV.Smooth.Arith

/-!
# Construction of divided increments

The local inverse to doubling in parameters has admissible series.
Iteration then controls all grid levels.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.MX.Path

variable {X : AV} (p : X.Params) {σ : Type} {y z : X.Arc σ}

private def double (p : X.Params) := p.evalInf ((2 : ℕ) • p.arc 0)

private def half (p : X.Params) := scalarInverse 2 (double p)

variable [SmoothKit]

private lemma jet : ScalarJet 2 (double p) where
  cc := p.cc_center (by simp)
  ne := by norm_num
  lin i j := by
    rw [double, two_smul, p.lin_center_add (by simp) (by simp), p.evalInf_arc_zero, two_mul]

private lemma half_hs : HasSubst (half p) :=
  (jet p).inverse_hasSubst

private lemma half_divides :
    ((2 : ℕ) • p.arc 0).subst (half p) = p.arc 0 := by
  refine p.ext_center (by simp) (by simp) fun i => ?_
  rw [p.evalInf_subst _ (half_hs p), p.evalInf_arc_zero]
  exact (jet p).subst_inverse i

private lemma half_double (hy : y.base = 0) (i) :
    subst (p.evalInf ((2 : ℕ) • y)) (half p i) = p.evalInf y i := by
  have h : p.evalInf ((2 : ℕ) • y) =
      fun j => subst (p.evalInf y) (double p j) := by
    funext j
    rw [double, ← p.evalInf_subst _ (p.hs_center hy), PV.Inf.nsmul_subst, p.arc_center hy]
  rw [h, ← subst_comp_subst_apply (jet p).hasSubst (p.hs_center hy), half,
    (jet p).inverse_subst, subst_X (p.hs_center hy)]

include p in
private lemma double_inj (hy : y.base = 0) (hz : z.base = 0)
    (h : (2 : ℕ) • y = (2 : ℕ) • z) : y = z :=
  p.ext_center hy hz fun _ => by rw [← half_double p hy, ← half_double p hz, h]

include p in
private lemma inject (l : ℕ) (hy : y.base = 0) (hz : z.base = 0)
    (h : (2^l : ℕ) • y = (2^l : ℕ) • z) : y = z := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    apply ih
    apply double_inj p (by simp [hy]) (by simp [hz])
    simpa [pow_succ', mul_smul] using h

private lemma divides_step (l : ℕ) (h : (2^l : ℕ) • p.inc l = p.arc 0) :
    (2^(l+1) : ℕ) • (p.inc l).subst (half p) = p.arc 0 := by
  rw [← PV.Inf.nsmul_subst, pow_succ', mul_smul, h, half_divides]

private lemma divides (l : ℕ) : (2^l : ℕ) • p.inc l = p.arc 0 := by
  induction l with
  | zero => exact p.nsmul_inc_of_exists _ ⟨p.arc 0, by simp, by simp⟩
  | succ l ih => exact p.nsmul_inc_of_exists _ ⟨_, by simp, divides_step p l ih⟩

private lemma inc_zero : p.inc 0 = p.arc 0 := by simpa using divides p 0

private lemma inc_step (l : ℕ) : p.inc (l+1) = (p.inc l).subst (half p) :=
  inject p (l+1) (by simp) (by simp)
    ((divides p (l+1)).trans (divides_step p l (divides p l)).symm)

attribute [local instance] admKit

variable [DiscKit] {K : Amb} [NumberField K]

private lemma arc_adm (hX : X.Defined K) (hp : p.Defined K)
    {x : X} (hx : X.Rat K x) (hr : p.Reg x) : (p.arc x).Adm K := by
  haveI := hX.algebraic
  obtain ⟨C,hC⟩ := DiscKit.arc_gauss (hp.mono (le_alg K)) (hx.mono (le_alg K)) hr
  exact ⟨fun i => ⟨hp.rat_arc hX hx hr i, C, fun w => hC w i⟩⟩

private lemma half_adm (hX : X.Defined K) (hp : p.Defined K) (i) :
    Adm K (half p i) :=
  (jet p).adm_inverse (ofNat_mem K 2) (p.adm_evalInf hp
    ((arc_adm p hX hp hX.rat_zero p.reg_zero).nsmul 2 hX)) i

private lemma inc_adm (hX : X.Defined K) (hp : p.Defined K) (l : ℕ) :
    (p.inc l).Adm K := by
  induction l with
  | zero =>
    rw [inc_zero]
    exact arc_adm p hX hp hX.rat_zero p.reg_zero
  | succ l ih =>
    rw [inc_step]
    exact ih.subst (half_hs p) (half_adm p hX hp)

theorem pathKit : PathKit where
  toAdmKit := admKit
  nsmul_inc p l := divides p l
  nsmul_inj p _ _ l _ _ := inject p l
  adm_arc p _ _ hX := arc_adm p hX
  adm_inc p _ _ hX := inc_adm p hX
  gauss_inc p _ _ hX hp :=
    gauss_sequence (half_adm p hX hp) (jet p).inverse_cc (inc_adm p hX hp 0).coord
      (fun n i => by rw [inc_step, PV.Inf.subst_coord _ (half_hs p)])

end SAV.MX.Path
