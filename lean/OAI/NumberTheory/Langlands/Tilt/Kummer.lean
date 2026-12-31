module

public import OAI.NumberTheory.Langlands.Tilt.EpsPow
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# Kummer cocycles

For nonzero x in the tilt, the subgroup fixing the sharp has
`g • x = ε ^ (kummer x g) * x`. In particular the Kummer
cocycle `kummerP p` for the system of roots of p is defined
on the full Galois group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tilt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

lemma smul_eps (g : Gp p) :
    g • (eps p).val = epsPow p (cyclo ℚ_[p] p g).val := by
  ext n
  rw [val_smul, val_epsPow, val_eps, Cp.smul_algebraMap]
  rw [← map_pow, ← cyclo_spec p g _ (Sen.zeta_primitive p n).pow_eq_one]
  rfl

lemma smul_epsPow (g : Gp p) (u : ℤ_[p]) :
    g • epsPow p u = epsPow p ((cyclo ℚ_[p] p g).val * u) := by
  refine PadicInt.denseRange_natCast.induction_on u (isClosed_eq (by fun_prop) (by fun_prop))
    fun k => ?_
  rw [epsPow_natCast, smul_pow', smul_eps, epsPow_mul_natCast]

variable {x : Tilt p (Cp p)} {g h : Gp p}

/-- Kummer cocycle on the stabilizer of the sharp of a nonzero x. -/
def kummer (x : Tilt p (Cp p)) (g : Gp p) : ℤ_[p] :=
  Function.invFun (epsPow p) (g • x / x)

lemma epsPow_kummer (hx : x ≠ 0) (hg : g • x.sharp = x.sharp) :
    epsPow p (kummer x g) = g • x / x := by
  apply Function.invFun_eq
  refine (existsUnique_epsPow ?_).exists
  have hx' : x.sharp ≠ 0 := by simpa only [← norm_pos_iff, norm_sharp] using hx
  rw [map_div₀, sharp_smul, hg, div_self hx']

lemma smul_eq_kummer (hx : x ≠ 0) (hg : g • x.sharp = x.sharp) :
    g • x = epsPow p (kummer x g) * x := by
  rw [epsPow_kummer hx hg, div_mul_cancel₀ _ hx]

lemma kummer_mul (hx : x ≠ 0) (hg : g • x.sharp = x.sharp) (hh : h • x.sharp = x.sharp) :
    kummer x (g * h) = kummer x g + (cyclo ℚ_[p] p g).val * kummer x h := by
  apply injective_epsPow p
  apply mul_right_cancel₀ hx
  rw [← smul_eq_kummer hx (by rw [mul_smul, hh, hg]), mul_smul, smul_eq_kummer hx hh,
    smul_mul', smul_epsPow, smul_eq_kummer hx hg, epsPow_add, mul_left_comm, mul_assoc]

lemma kummer_one (hx : x ≠ 0) : kummer x 1 = 0 := by
  apply injective_epsPow p
  rw [epsPow_kummer hx (one_smul _ _), one_smul, div_self hx, epsPow_zero]

lemma continuous_kummer {G : Type*} [TopologicalSpace G] {f : G → Gp p}
    (hf : Continuous f) (hx : x ≠ 0) (hs : ∀ g, f g • x.sharp = x.sharp) :
    Continuous (fun g => kummer x (f g)) := by
  apply (isEmbedding_epsPow p).isInducing.continuous_iff.mpr
  exact ((hf.smul continuous_const).div_const x).congr (fun g => (epsPow_kummer hx (hs g)).symm)

/-- Kummer cocycle for p-flat. -/
def kummerP (p : ℕ) [Fact p.Prime] := kummer (pFlat p).val

variable (p)

private lemma pne : (pFlat p).val ≠ 0 := by
  rw [← scale_one]
  exact (depth_scale p 1).ne_zero

private lemma sp (g : Gp p) : g • (pFlat p).val.sharp = (pFlat p).val.sharp := by
  rw [sharp_pFlat, ← map_natCast (algebraMap ℚ_[p] (Cp p)), Cp.smul_algebraMap_base]

@[simp] lemma kummerP_one : kummerP p 1 = 0 := kummer_one (pne p)

@[fun_prop] lemma continuous_kummerP : Continuous (kummerP p) :=
  continuous_kummer continuous_id (pne p) (sp p)

variable {p}

lemma smul_pFlat (g : Gp p) :
    g • (pFlat p).val = epsPow p (kummerP p g) * (pFlat p).val :=
  smul_eq_kummer (pne p) (sp p g)

lemma kummerP_mul (g h : Gp p) :
    kummerP p (g * h) = kummerP p g + (cyclo ℚ_[p] p g).val * kummerP p h :=
  kummer_mul (pne p) (sp p g) (sp p h)

end OAI.NumberTheory.Langlands.Tilt
