module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Fiber
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Root
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Turn

/-! Inertia test in the Puiseux field. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab

open LaurentSeries

variable {A B : Type} [CommRing A] [CommRing B] (D : Tab A)

lemma mer_expand (x : A →+* ℂ) (m n : ℕ+) (r : D.L) :
    expand n (D.mer x m r) = D.mer x (n*m) r := by
  suffices (expand n).toRingHom.comp (D.mer x m) = D.mer x (n*m) from DFunLike.congr_fun this _
  apply D.extL
  · intro a; simp
  · simp [pow_mul]
    rw [mul_comm]

lemma mer_pow (x : A →+* ℂ) (m n : ℕ+) :
    ((D.pow m).mer x n).comp (D.toPow m) = D.mer x (n*m) := by
  apply D.extL
  · intro a; simp
  · rw [RingHom.comp_apply,toPow_z,map_pow,mer_z,mer_z,← pow_mul]
    rfl

lemma wheelRoot_pow (n : ℕ+) (m : ℕ) :
    wheelRoot n ^ m = qUnit (m / (n:ℕ) : ℂ) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_wheelRoot, q, ← Complex.exp_nat_mul]
  change _ = Complex.exp _
  congr 1
  ring

variable (f : B →+* D.L) (F : Type) [CommRing F] [Algebra B F] [Algebra.FiniteType B F]
    (x : A →+* ℂ)

lemma mildAt_iff (e : ℕ+) :
    D.HasInertiaBoundAt f F x e ↔ spin ((D.mer x 1).comp f) F wheel ^ (e:ℕ) = 1 := by
  rw [← map_pow]
  constructor
  · intro h
    ext p a
    obtain ⟨n,u,r⟩ := exists_rep p
    rw [spin_apply,Equiv.Perm.one_apply,← r,wheel_pow_send,wheelRoot_pow]
    have comm (b) := (Rep_branch _).mp ⟨_,r⟩ b
    simp only [RingHom.comp_apply,mer_expand,mul_one] at comm
    exact congrArg _ (h n ⟨u,comm⟩ a)
  · intro h n u a
    obtain ⟨p,r⟩ := (Rep_branch (base := (D.mer x 1).comp f) (e := n) u.toRingHom).mpr
      (fun b => by rw [RingHom.comp_apply,mer_expand,mul_one]; exact u.commutes b)
    apply (Series.send n).injective
    rw [← wheelRoot_pow, ← wheel_pow_send]
    rw [show Series.send n (u a) = p a from r a, ← spin_apply, h]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab
