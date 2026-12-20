module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Baton
public import OAI.NumberTheory.RankCircuits.XL.Classic.Jordan

/-! Jordan criterion on coefficients after washing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

def rinse (r : Primes) : Module.End ℂ Music :=
  HecL r ℂ - ((r : ℂ)+1) • LinearMap.id

theorem rinse_apply (r) (f : Music) : rinse r f = Hec r f - ((r : ℂ)+1) • f := rfl

theorem hec_rinse (q r : Primes) (f : Music) :
    Hec q (rinse r f) = rinse r (Hec q f) := by
  rw [rinse_apply, rinse_apply, Hec_sub, Hec_smul, Hec_comm]

theorem z_rinse (q r : Primes) (f : Music) :
    Zq q • rinse r f = rinse r (Zq q • f) := by
  rw [rinse_apply, rinse_apply, smul_sub, smul_comm (Zq q) (_ : ℂ)]
  congr 1
  simp only [Hec_formula, Finset.smul_sum, ← mul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Subgroup.mem_center_iff.mp (Zq_mem_center q)]

variable {N : ℕ} {q r : Primes} {f : Music}

theorem Sheet.rinse_sheet (hf : Sheet N f) (hr : ¬ r.val ∣ N) :
    Sheet N (rinse r f) :=
  (hf.hec hr).sub (hf.smul ((r : ℂ)+1))

variable [NeZero N]

theorem Sheet.rinse_first (hf : Sheet N f) (r : Primes) :
    note 1 (rinse r f) = note r.val f - (r.val+1 : ℕ) • note 1 f := by
  rw [rinse_apply, map_sub, map_smul, hec_note hf, ite_eq_right r.prop.not_dvd_one]
  simp

theorem rinse_jordan
    {x y : ℕ → ℂ} {a : ℂ} (hx : Records N x) (hy : Records N y)
    (c : Crisp N q) (hr : ¬ r.val ∣ N) (h : r.val ≡ 1 [MOD N])
    (tx : ∀ n, a * x n + y n = x (q.val*n) +
      if q.val ∣ n then q.val • x (n/q.val) else 0)
    (ty : ∀ n, a * y n = y (q.val*n) + if q.val ∣ n then q.val • y (n/q.val) else 0) :
    y r.val = (r.val+1 : ℕ) • y 1 := by
  obtain ⟨f,hf,rfl⟩ := ofRecords hx
  obtain ⟨g,hg,rfl⟩ := ofRecords hy
  obtain ⟨ex,_⟩ := c.pitch hf ((hf.smul a).add hg) (fun n _ => by
    simpa [note_eq] using tx n)
  obtain ⟨ey,z⟩ := c.pitch hg (hg.smul a) (fun n _ => by
    simpa [note_eq] using ty n)
  have hz : rinse r g = 0 := jordan (x := rinse r f) (a := a) (wash_full hf.full h)
    (wash_full hg.full h) ((hf.rinse_sheet hr).sphere c.away) ((hg.rinse_sheet hr).sphere c.away)
    (by rw [z_rinse,z]) (by rw [hec_rinse,ex,map_add,map_smul]) (by rw [hec_rinse,ey,map_smul])
  exact sub_eq_zero.mp ((hg.rinse_first r).symm.trans (by rw [hz,map_zero]))

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
