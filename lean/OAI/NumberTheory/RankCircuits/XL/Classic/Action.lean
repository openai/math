module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Tone
public import OAI.NumberTheory.RankCircuits.XL.Auto.QGroup

/-! QG action on Tone -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

def rational : QG →* G := GL2.toGL.toMonoidHom.comp QG.toGL2

def arch : QG →* GL (Fin 2) ℝ := toReal.comp rational

section
variable (g : QG)

theorem rational_apply : rational g = GL2.toGL g.m := rfl

open Matrix in
theorem rational_val : (rational g).val = !![g.m.a,g.m.b;g.m.c,g.m.d] := rfl

theorem rational_pos : 0 < (rational g).det.val := by
  rw [rational_apply, GL2.det_toGL]; exact g.pos

@[simp]
theorem rational_sgQ (γ : SG) : rational (sgQ γ) = qsl γ := by
  apply Units.ext
  rw [val_qsl, rational_val]
  simp

theorem arch_apply : arch g = toReal (rational g) := rfl

theorem arch_pos : 0 < (arch g).det.val := toReal_pos (rational_pos g)

@[simp]
theorem arch_sgQ (γ : SG) :
    arch (sgQ γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  rw [arch_apply, rational_sgQ, toReal_qsl]

end

namespace Tone
open SlashAction

instance : SMul QG Tone := ⟨fun g f => f.slash (rational g⁻¹)⟩

variable (g : QG) (f : Tone)

theorem smul_def : g • f = f.slash (rational g⁻¹) := rfl
theorem inv_smul_def : g⁻¹ • f = f.slash (rational g) := by rw [smul_def, inv_inv]
theorem val_inv_smul : val (g⁻¹ • f) = f.val ∣[(2:ℤ)] rational g := by rw [inv_smul_def, val_slash]
theorem val_inv_sgQ (γ : SG) : val ((sgQ γ)⁻¹ • f) = f.val ∣[(2:ℤ)] γ := by
  rw [val_inv_smul, rational_sgQ, slash_qsl]

instance : DistribMulAction QG Tone where
  one_smul f := val_inj (by rw [smul_def, inv_one, map_one, val_slash, slash_one])
  mul_smul g h f := val_inj (by simp only [smul_def, mul_inv_rev, map_mul, val_slash, slash_mul])
  smul_zero g := val_inj (by rw [smul_def, val_slash, map_zero, zero_slash])
  smul_add g f f' := val_inj (by simp only [smul_def, val_slash, map_add, add_slash])

instance : SMulCommClass QG ℂ Tone :=
  ⟨fun g a f => val_inj <| by
    simp only [smul_def, val_slash, map_smul, rat_smul_slash (rational_pos g⁻¹)]⟩

instance : SMulCommClass ℂ QG Tone := .symm ..

theorem Cusp.move {f : Tone} (hf : f.Cusp) (g : QG) : (g • f).Cusp := hf.slash _

theorem at_iff {Γ : Subgroup SG} : f.At Γ ↔ ∀ γ ∈ Γ, sgQ γ • f = f := by
  unfold At InvAt
  refine forall_congr' fun γ => forall_congr' fun _ => ?_
  rw [← val_inv_sgQ, val_inj.eq_iff, inv_smul_eq_iff, eq_comm]

theorem cusp_iff_lim : f.Cusp ↔ ∀ g : QG, lim (g • f) = 0 := by
  refine ⟨fun h g => zeroAt_iff.mp (h.move g).infty, fun h => cusp_iff.mpr fun γ => ?_⟩
  rw [← val_inv_sgQ]
  exact zeroAt_iff.mpr (h _)

end Tone

@[simp]
theorem rational_scalar (u : ℚˣ) : rational (QG.scalar u) = Zmat u := by
  apply Units.ext; rw [val_Z u.ne_zero, rational_val]; simp

@[simp]
theorem Tone.scalar_smul (u : ℚˣ) (f : Tone) : QG.scalar u • f = f := by
  apply Tone.val_inj
  rw [Tone.smul_def, ← map_inv, Tone.val_slash, rational_scalar, slash_Z u⁻¹.ne_zero]
  simp

section
variable (g : QG) {a b d : ℚ}

theorem tri_pos (h : g.m.c = 0) : 0 < g.m.a * g.m.d := by
  simpa [h] using (show 0 < g.m.a * g.m.d - g.m.b * g.m.c from g.pos)

theorem tri_B (h : g.m.c = 0) : rational g = Bmat g.m.a g.m.b g.m.d := by
  apply Units.ext; rw [rational_val, val_B (tri_pos g h), h]

theorem Tone.lim_tri (h : g.m.c = 0) (f : Tone) :
    lim (g⁻¹ • f) = lim f * g.m.a / g.m.d := by
  rw [inv_smul_def, tri_B g h, lim_slash_B _ (tri_pos g h)]

@[simp] theorem rational_upper (b : ℚ) : rational (QG.upper b) = Umat b := by
  apply Units.ext; rw [rational_val, val_U]; simp

@[simp] theorem rational_diagA (ha : 0 < a) : rational (QG.diagA a ha) = Bmat a 0 1 := by
  apply Units.ext; rw [rational_val, val_B (by simpa)]; simp

@[simp] theorem rational_diagD (hd : 0 < d) : rational (QG.diagD d hd) = Bmat 1 0 d := by
  apply Units.ext; rw [rational_val, val_B (by simpa)]; simp

end

end OAI.NumberTheory.RankCircuits.XL.Classic
