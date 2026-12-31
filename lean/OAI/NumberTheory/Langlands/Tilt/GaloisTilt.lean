module

public import OAI.NumberTheory.Langlands.PerfectoidBasic
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Galois action on the tilt of Cp
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Tilt

variable {p : ℕ} [Fact p.Prime]

/-- Action by functoriality. -/
def galois (g : Gp p) : Tilt p (Cp p) →+* Tilt p (Cp p) :=
  map p (MulSemiringAction.toRingHom _ _ g) (continuous_const_smul g)

instance : SMul (Gp p) (Tilt p (Cp p)) := ⟨fun g => galois g⟩

lemma galois_apply (g : Gp p) (x : Tilt p (Cp p)) : galois g x = g • x := rfl

@[simp] lemma val_smul (g : Gp p) (x : Tilt p (Cp p)) (n : ℕ) :
    (g • x).val n = g • x.val n := rfl

@[simp] lemma sharp_smul (g : Gp p) (x : Tilt p (Cp p)) :
    (g • x).sharp = g • x.sharp := rfl

instance : MulSemiringAction (Gp p) (Tilt p (Cp p)) where
  one_smul x := ext (fun n => by rw [val_smul, one_smul])
  mul_smul g h x := ext (fun n => by rw [val_smul, val_smul, val_smul, mul_smul])
  smul_zero g := map_zero (galois g)
  smul_add g x y := map_add (galois g) x y
  smul_one g := map_one (galois g)
  smul_mul g x y := map_mul (galois g) x y

lemma norm_smul_galois (g : Gp p) (x : Tilt p (Cp p)) :
    ‖g • x‖ = ‖x‖ := by
  rw [← norm_sharp, sharp_smul]
  simpa using (isometry_smul (Cp p) g).dist_eq x.sharp 0

instance : IsIsometricSMul (Gp p) (Tilt p (Cp p)) where
  isometry_smul g := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul_galois]

instance : ContinuousSMul (Gp p) (Tilt p (Cp p)) where
  continuous_smul := isEmbedding_val.isInducing.continuous_iff.mpr
    (continuous_pi (fun n => continuous_fst.smul ((continuous_val n).comp continuous_snd)))

end OAI.NumberTheory.Langlands.Tilt
