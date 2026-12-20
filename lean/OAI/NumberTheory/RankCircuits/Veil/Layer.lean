module
public import OAI.NumberTheory.RankCircuits.Veil.Gate
public import OAI.NumberTheory.RankCircuits.Harp.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Spectral.Shift
open EC

private theorem support_shift {G K L B : Type*} [AddCommGroup G] {_ft : Fintype G}
    [Field K] [CharZero K] [DecidableEq L] {s : Shift G L B} {χ : Bichar G K}
    {u : B × G → K} {a b} (h : s.mat χ u a b ≠ 0)
    (hp : χ.Perfect) (p : G → G) (w : G)
    (symm : ∀ x y, χ (p x) y = χ x (p y))
    (pull : ∃ f : G → K, ∀ c x, u (c,x) = χ x w * f (p x)) :
    ∃ x, a = s.go (w + p x) b := by
  classical
  obtain ⟨f,t⟩ := pull
  rw [row] at h
  obtain ⟨z,_,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at k
  · simp_rw [t] at k
    rw [kern_shift hp, kern_affine hp hp p p (fun _ => 1)
      (fun x y => by rw [one_mul]; exact symm x y) (v:=f) (fun _ => rfl)] at k
    obtain ⟨x,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
    split at ne
    next e => exact ⟨x, by rwa [← e,add_sub_cancel]⟩
    next => contradiction
  · contradiction

end Spectral.Shift

namespace Igneous.Rack
open EC

variable {E : Env} {r : Rack} {j : Job E}

def veil (c : ℕ) (ρ : r.Registry j) : r.Line j :=
  fun p => ∏ i, j.veilGate c (ρ i) (p.2 i)

theorem veil_ward (c : ℕ) (ρ : r.Registry j) (p) :
    j.Ward (Nat.card r.Axis * (2*j.k^4)) 0 (veil c ρ p) := by
  simpa only [veil,Nat.card_eq_fintype_card,Finset.sum_const,
    Finset.card_univ,smul_zero,smul_eq_mul] using
    Job.ward_prod Finset.univ (fun i _ => j.veilGate_ward c (ρ i) (p.2 i))

def VeilShift (c : ℕ) (ρ η : r.Registry j) : Prop :=
  ∃ x : r.Registry j, (∀ i, ρ i = 0 → x i = 0) ∧ η = ρ + c • x

theorem veil_support {c} {ρ : r.Registry j} {a b : r.Actor j}
    (h : play (veil c ρ) a b ≠ 0) :
    ∃ η, VeilShift c ρ η ∧ a = actorShift (fun _ => η) b := by
  classical
  rw [play_eq] at h
  let mask (x : r.Registry j) : r.Registry j := fun i => if ρ i = 0 then 0 else x i
  let p (x : r.Registry j) := c • mask x
  have symm (x y) : r.pitch j (p x) y = r.pitch j x (p y) := by
    simp only [pitch,Bichar.pi_apply,p,mask,Pi.smul_apply]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split <;> simp [Bichar.nsmul_left,Bichar.nsmul_right]
  obtain ⟨x,e⟩ := Spectral.Shift.support_shift h (r.pitch_perfect j) p ρ symm (by
    choose f k using j.veilGate_fourier c
    refine ⟨fun y => ∏ i, if ρ i = 0 then 1 else f (ρ i) (y i),fun _ x => ?_⟩
    simp only [veil,pitch,Bichar.pi_apply,p,mask,Pi.smul_apply,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases n : ρ i = 0
    · simp [n]
    · rw [ite_eq_right n, ite_eq_right n, k])
  exact ⟨_, ⟨mask x,fun i n => ite_eq_left n, rfl⟩,e⟩

end Igneous.Rack
end OAI.NumberTheory.RankCircuits
