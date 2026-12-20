module

public import OAI.NumberTheory.RankCircuits.XL.GK.Carry
public import OAI.NumberTheory.RankCircuits.XL.GK.Flank

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Auto.Hecke
open Analytic Analytic.FieldChart

variable {N n : ℕ} {p : Primes}

lemma step_line_none (q : Primes) :
    FieldChart.Line (step q N none)⁻¹ q.val 0 := by
  have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  convert line_of_upper ((step q N none)⁻¹) (by simp [GL2.inv_c]) using 1
  all_goals simp [GL2.inv_a, GL2.inv_b, GL2.inv_d, step, hq]

lemma step_line_some (q : Primes) (i : Fin q.val) :
    FieldChart.Line (step q N (some i))⁻¹ (q.val : ℚ)⁻¹ (-(i.val*N : ℚ)/q.val) := by
  have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  convert line_of_upper ((step q N (some i))⁻¹) (by simp [GL2.inv_c]) using 1
  all_goals simp [GL2.inv_a, GL2.inv_b, GL2.inv_d, step, stepA, hq, GL2.inv_c]
  ring


variable [NeZero N]

lemma step_phase (q : Primes) (i : Fin q.val) (hd : q.val ∣ n) :
    (phase (-(i.val*N : ℚ)/q.val) N : ℂ)^n = 1 := by
  obtain ⟨j,rfl⟩ := hd
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [pow_mul,phase,Units.val_mk0,← Complex.exp_nat_mul]
  suffices Complex.exp ((q.val : ℂ) * (2*Real.pi*Complex.I*
    ((-(i.val*N:ℚ)/q.val:ℚ):ℂ)/N)) = 1 by rw [this,one_pow]
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(i.val:ℤ),?_⟩
  push_cast
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  field_simp


lemma pass_free [Canvas] [DistribMulAction QG (V p)] [SMulCommClass QG ℤ_[p] (V p)]
    (move : ∀ (g : QG) (w : V p) (f : X), Rep p.val w f → Rep p.val (g • w) (ratAct g f))
    {s : Sect (V p)} (hs : Fixed (Level.full N) s) (c : Centered s)
    {q : Primes} (hq : ¬ q.val ∣ N) (hne : p ≠ q)
    {t : ℤ_[p]} (eig : Hec q s = t • s) (hn : 0 < n) (hd : q.val ∣ n)
    (h : ∀ a, Hidden N n (s (flank a))) (b : UnitHat) :
    Hidden N (n+1) (s (flank b)) := by
  obtain ⟨z,hz⟩ := h b
  refine hz.grow hn ?_
  let a := primeHat q * b
  have ba : (primeHat q)⁻¹ * a = b := inv_mul_cancel_left _ _
  have qq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  let M := N*q.val
  have left : Reading M n (Hec q s (flank a)) 0 := by
    obtain ⟨y,r⟩ := h a
    rw [eig, Sect.smul_apply,
      Primary.smul_eq_residue t (k:=1) (by rw [pow_one]; exact r.kill)]
    exact ((r.nsmul hn _).expand ⟨q.val,q.prop.pos⟩).cut hn
      (lt_mul_of_one_lt_right hn q.prop.one_lt)

  have right : Reading M n (Hec q s (flank a)) (q.val*z) := by
    rw [flank_hec hq hs c, ba, show q.val*z = 0 + ∑ _ : Fin q.val, z from by simp]
    refine Reading.add ?_ (Reading.sum hn (fun i _ => ?_)) hn
    · obtain ⟨y,r⟩ := h (primeHat q * a)
      refine (r.line (step_line_none (N:=N) q) ⟨q.val^2,pow_pos q.prop.pos 2⟩ ?_
        (move _ _) (by simp [phase]) hn.ne').cut hn
        (lt_mul_of_one_lt_right hn (one_lt_pow₀ q.prop.one_lt (by decide)))
      change _ = ((q.val^2 : ℕ) : ℚ) / ((N*q.val : ℕ) : ℚ)
      push_cast
      field_simp
    · have speed : (q.val : ℚ)⁻¹ / N = ((1:ℕ+) : ℚ) / M := by simp [M]; ring
      have hz' := hz.line (step_line_some (N:=N) q i) 1 speed
        (move _ _) (step_phase q i hd) hn.ne'
      simpa using hz'
  have hq' : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have mem := mul_mem (atP_inv_other (Ne.symm hne)) (right.low hn left)
  rwa [← mul_div_assoc,inv_mul_cancel_left₀ hq'] at mem

end OAI.NumberTheory.RankCircuits.XL.GK
