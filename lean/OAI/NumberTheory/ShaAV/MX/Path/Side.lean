module

public import OAI.NumberTheory.ShaAV.MX.Path.Block
public import OAI.NumberTheory.ShaAV.MX.Path.Change
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
import OAI.NumberTheory.ShaAV.Analytic.Gauss

/-!
# Operators beside the transfer

Both comparisons use operators on the full series in probe and packet
variables: substitute fixed series, then multiply by a varying power of
a fixed factor. The resulting restricted matrices have controlled costs:
all growth rates are bounded independently of truncation and power,
thanks to admissibility.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.MX.Path

structure Side (K : Amb) (G σ : Type) where
  var : Unit ⊕ σ → MvPowerSeries (Unit ⊕ σ) ℂ
  subst : HasSubst var
  adm_var i : Adm K (var i)
  fac : G → MvPowerSeries (Unit ⊕ σ) ℂ
  adm_fac g : Adm K (fac g)

namespace Side

variable {K : Amb} {G σ : Type} (s : Side K G σ) (w : σ → ℕ)

def op (t : ℕ) (g : G) : Op (Unit ⊕ σ) ℂ :=
  (LinearMap.mulLeft ℂ (s.fac g ^ t)).comp (substAlgHom s.subst).toLinearMap

lemma op_apply (t : ℕ) (g : G) (f) :
    s.op t g f = s.fac g ^ t * MvPowerSeries.subst s.var f := by
  simp [op]

lemma op_monomial (t : ℕ) (g : G) (d) :
    s.op t g (monomial d 1) = s.fac g ^ t * d.prod (fun i n => s.var i ^ n) := by
  rw [op_apply, subst_monomial s.subst, map_one, one_mul]

def mat (N k t : ℕ) := block w N k (s.op t)

variable [Finite σ]

lemma mem [AdmKit] [NumberField K] (N k t : ℕ) (x y) : s.mat w N k t x y ∈ K := by
  classical
  rw [mat, block_apply]
  split
  · rw [op_monomial]
    exact (((s.adm_fac _).pow _).mul
      (Adm.prod (fun i _ => (s.adm_var i).pow _))).mem _
  exact K.zero_mem

lemma bound [Finite G] (hw : ∀ i, 0 < w i) :
    ∃ A : Slack, ∀ N k t (v : World) x y,
      v.v (s.mat w N k t x y) ≤ A v ^ (t + 2 * (k + N)) := by
  classical
  obtain ⟨A,hA⟩ := Adm.uniform (K := K) (f := Sum.elim s.var s.fac)
    (by rintro (i | g); exact s.adm_var i; exact s.adm_fac g)
  refine ⟨A, fun N k t v x y => ?_⟩
  rw [mat, block_apply]
  split
  swap
  · rw [map_zero]; exact pow_nonneg (A.nonneg v) _
  rw [op_monomial]
  have h := (((hA v (.inr x.1.1)).pow t).mul
    (v.gauss_prod (key y).support (fun i _ => (hA v (.inl i)).pow (key y i)))).coeff_uniform
    (inv_pos.mpr (A.pos v)) (key x)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (A.pos v) _),
    Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add] at h
  refine h.trans (pow_le_pow_right₀ (A.one_le v) ?_)
  change t + Finsupp.degree (key y) + Finsupp.degree (key x) ≤ _
  have := degree_key_le hw x
  have := degree_key_le hw y
  omega

end Side

/-- Invertible probe-change operator. -/
structure ProbeSide (K : Amb) (G σ : Type) where
  change : Change K
  fac : G → MvPowerSeries (Unit ⊕ σ) ℂ
  adm_fac g : Adm K (fac g)
  unit g : IsUnit (fac g)

namespace ProbeSide

variable [AdmKit] {K : Amb} [NumberField K] {G σ : Type} [Finite σ]
variable (s : ProbeSide K G σ) (w : σ → ℕ) (N k t : ℕ)

def side : Side K G σ where
  var := s.change.extVar σ
  subst := s.change.hs_extVar σ
  adm_var := s.change.extVar_adm σ
  fac := s.fac
  adm_fac := s.adm_fac

def symm : ProbeSide K G σ where
  change := s.change.symm
  fac g := subst (s.change.symm.extVar σ) (Ring.inverse (s.fac g))
  adm_fac g := (s.adm_fac g).inverse.subst (s.change.symm.hs_extVar σ)
    (s.change.symm.extVar_adm σ)
  unit g := by
    rw [← substAlgHom_apply (s.change.symm.hs_extVar σ)]
    exact IsUnit.map _ (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _ (s.unit g)))

lemma tracks (g : G) : Tracks (· ≤ ·) (s.side.op t g) :=
  Tracks.comp (fun _ _ _ h₁ h₂ => le_trans h₁ h₂) (Tracks.mulLeft _) (s.change.tracks σ)

lemma op_apply (g : G) (f) :
    s.side.op t g f = s.fac g ^ t * subst (s.change.extVar σ) f :=
  s.side.op_apply ..

lemma support (x y) (h : s.side.mat w N k t x y ≠ 0) :
    x.1.1 = y.1.1 ∧ x.2 ≤ y.2 := by
  obtain ⟨hg,hle⟩ := block_support _ (s.tracks t) h
  have hp := hle (.inl ())
  rw [key_inl, key_inl] at hp
  exact ⟨hg, Fin.rev_le_rev.mp hp⟩

variable [Fintype (Row G w N k)]

lemma action {ι : Type*} (V : Matrix (Row G w N k) ι ℂ)
    (x : Row G w N k) (y : ι) (f : MvPowerSeries (Unit ⊕ σ) ℂ)
    (hv : ∀ z, x.1.1 = z.1.1 → V z y = coeff (key z) f) :
    (s.side.mat w N k t * V) x y =
      coeff (key x) (s.fac x.1.1 ^ t * subst (s.change.extVar σ) f) := by
  rw [Matrix.mul_apply, ← op_apply]
  exact block_exact _ (s.tracks t) x (V · y) f hv

variable [DecidableEq (Row G w N k)]

lemma mul_symm : s.side.mat w N k t * s.symm.side.mat w N k t = 1 := by
  rw [Side.mat, Side.mat, block_mul _ _ (s.tracks t), ← block_id]
  apply congrArg
  funext g
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, op_apply, op_apply]
  change _ * subst _ (subst (s.change.symm.extVar σ) (Ring.inverse (s.fac g)) ^ t *
    subst (s.change.symm.extVar σ) f) = f
  rw [subst_mul (s.change.hs_extVar σ), subst_pow (s.change.hs_extVar σ),
    s.change.subst_subst_extVar, s.change.subst_subst_extVar,
    ← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (s.unit g), one_pow, one_mul]

lemma isUnit : IsUnit (s.side.mat w N k t) :=
  IsUnit.of_mul_eq_one _ (s.mul_symm w N k t)

end ProbeSide
end SAV.MX.Path
