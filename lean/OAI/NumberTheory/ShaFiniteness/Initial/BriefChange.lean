module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseBill
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat

/-!
# The canonical sublattice has bounded range
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp) (p : Nat.Primes)

theorem brief_changeY :
    RC.Brief (u.z.changeY (lip s) (std p) .canon .sep).range := by
  obtain ⟨w,hw⟩ := exists_gt (s.ram u.d p)
  have h := u.range_changeY s p hw
  rw [Scale.res_std] at h
  exact (RC.brief_rollIm _ (HasSt.ofReal _ w).bdd).mono h

end OAI.NumberTheory.ShaFiniteness.Init.Play
