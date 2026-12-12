module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalGelfand
import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalClassification

/-!
# Whittaker recurrences
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

namespace Kirillov

variable {q : Primes} {π : Rep.{0} ℂ (GLq q)}
variable {f : π →ₗ[ℂ] ℂ} {t δ : ℂ} {v : π}

theorem ev_U (hf : IsWhitt π f) (y) (hy : 0 ≤ ordq q y) (v) :
    ev f y (U π v) = q * ev f (πq q * y) v := by
  rw [U_apply,map_sum]
  have term (j : Fin q) : ev f y (π.ρ (n q j.val * a q (πq q)) v) = ev f (πq q * y) v := by
    have hj : (j.val : ℚ_[q]) ∈ disk q 0 := (mem_disk_zero ..).mpr (by rw [← PadicInt.coe_natCast]; exact (j.val : ℤ_[q]).prop)
    rw [act_mul,ev_n hf, ψ_disk hj ((coe_mem_disk ..).mpr (by simpa)),one_mul,ev_a,mul_comm]
  simp_rw [term]
  simp

theorem ev_R (h : π.IsSmooth) (hf : IsWhitt π f) (s : ℕ) (y) (hy : 0 ≤ ordq q y) (v) :
    ev f y (R π s v) = q * ev f (πq q * y) v := by
  change ev f y ((q:ℂ) • nav π 0 s (π.ρ (a q (πq q)) v)) = _
  rw [map_smul, ev_nav hf h (by rw [sub_zero,coe_mem_disk]; omega),smul_eq_mul,
      ev_a,mul_comm y]

theorem recurs_of_shift (h : Generic π) (hc : RecData π t δ)
    (L : Module.End ℂ π) (V : Submodule ℂ π)
    (V_L : ∀ {v}, v ∈ V → L v ∈ V)
    (j_L : ∀ v, j π (L v) = A π (πq q) (j π v))
    (shift : ∀ y, 0 ≤ ordq q y → ∀ v, ev f y (L v) = q * ev f (πq q * y) v)
    (hv : v ∈ V) (y) (hy : 0 ≤ ordq q y)
    (he : ∀ w ∈ V, j π w = 0 → ev f y w = 0) :
    Recurs t δ (fun x => ev f x v) y := by
  have poly : j π (L (L v) - t • L v + δ • v) = 0 := by
    rcases h.classify with ⟨α,β,p⟩|p
    · obtain ⟨rfl,rfl⟩ := hc α β p
      obtain ⟨_,hf⟩ := (p.occurs h).flag h
      rw [map_add,map_sub,map_smul,map_smul,j_L,j_L,hf.poly]
    · exact (p.jac h.ai).allEq ..
  specialize he _ (V.add_mem (V.sub_mem (V_L (V_L hv))
    (V.smul_mem _ (V_L hv))) (V.smul_mem _ hv)) poly
  rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,shift _ hy,shift y hy,
    shift _ (by rw [ordq_mul,ordq_πq]; omega), ← mul_assoc (πq q), ← pow_two] at he
  unfold Recurs
  linear_combination he

theorem ev_of_nil (h : π.IsSmooth) (hf : IsWhitt π f) {m n : ℕ}
    (hv : (R π m ^ n) v = 0) (y) (hy : (n : ℤ) ≤ ordq q y) :
    ev f y v = 0 := by
  induction n generalizing v y with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hv
    rw [hv,map_zero]
  | succ n ih =>
    have hy' : (n : ℤ) ≤ ordq q ((πq q)⁻¹ * y) := by rw [ordq_mul,ordq_inv,ordq_πq]; omega
    rw [pow_succ,Module.End.mul_apply] at hv
    specialize ih hv _ hy'
    rw [ev_R h hf _ _ (by omega), mul_inv_cancel_left] at ih
    exact (mul_eq_zero.mp ih).resolve_left (Nat.cast_ne_zero.mpr q.prop.ne_zero)

theorem recurs (q) (m : ℕ) :
    ∃ D : ℕ, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
      ∀ t d, RecData π t d →
      ∀ f, IsWhitt π f →
      ∀ v ∈ π.Fixed (Kp q m), ∀ y, (D : ℤ) ≤ ordq q y →
        Recurs t d (fun x => f (π.ρ (a q x) v)) y := by
  obtain ⟨D,hD⟩ := dim_bounded _ (isOpen_Kp q (m+1))
  refine ⟨D, fun π h t d hc f hf v hv y hy => recurs_of_shift h hc _ _
    (R_mem h.smooth (Nat.succ_pos m)) (j_R h.smooth _) (ev_R h.smooth hf _)
    (π.Fixed_anti (Kp_anti q (Nat.le_succ m)) hv) _ (by omega) ?_⟩
  exact fun w hw hj => ev_of_nil h.smooth hf (R_nil_bound h.adm (Nat.succ_pos _) hw hj) y
    ((Int.ofNat_le.mpr (hD π h)).trans hy)

theorem recurs_dia (h : Generic π) (hc : RecData π t δ) (hf : IsWhitt π f)
    (η θ : XT q) (hv : ∀ g : I q, π.ρ g v = dia q η θ g • v)
    (y) (hy : 0 ≤ ordq q y) :
    Recurs t δ (fun x => f (π.ρ (a q x) v)) y := by
  have hp := ProbeDepth.of_tame η θ
  refine recurs_of_shift h hc _ (hp.probe π) hp.U_mem (j_U π) (ev_U hf) ?_ y hy
    (fun w hw hj => by rw [hp.j_eq_zero h.smooth hw hj,map_zero])
  intro g
  rw [ProbeDepth.char_tame]
  exact hv g

theorem ev_spherical_unit (hv : v ∈ π.Fixed (K q)) (y) (hy : ordq q y = 0) :
    ev f y v = f v := by
  have ha := (a_mem_K q y).mpr ((ordq_zero ..).mp hy)
  rw [ev,LinearMap.comp_apply,(π.mem_Fixed).mp hv _ ha]

theorem spherical_ne (h : Generic π) (hf : IsWhitt π f) (hn : f ≠ 0)
    (hv : v ∈ π.Fixed (K q)) (hne : v ≠ 0) : f v ≠ 0 := by
  obtain ⟨y,hy,hny⟩ := detect (m := 0) h hf hn (by rwa [Kp_zero]) hne
  rwa [ev_spherical_unit hv _ ((annulus_zero _).mp hy)] at hny

theorem spherical_step (hf : IsWhitt π f) (ht : T π v = t • v) (hs : S π v = δ • v)
    (y) (hy : 1 ≤ ordq q y) :
    q * ev f y v = t * ev f ((πq q)⁻¹ * y) v - δ * ev f ((πq q)⁻¹ * y * (πq q)⁻¹) v := by
  have e := congrArg (ev f ((πq q)⁻¹ * y)) ht
  rw [T_apply,map_add,ev_U hf _ (by rw [ordq_mul,ordq_inv,ordq_πq]; omega),mul_inv_cancel_left] at e
  rw [eq_sub_iff_add_eq, ← smul_eq_mul δ, ← map_smul, ← hs, S_apply, ← ev_a,
      ← act_mul, ← G2.a_d, map_inv, inv_mul_cancel_left, e, map_smul, smul_eq_mul]

theorem spherical (hf : IsWhitt π f) (hv : v ∈ π.Fixed (K q))
    (ht : T π v = t • v) (hs : S π v = δ • v) (y) :
    ev f y v = f v * sphW q t (q*δ) y := by
  have hn y (hy : ¬0 ≤ ordq q y) : ev f y v = 0 := by
    by_contra he
    exact hy (by simpa using support hf (nfix_Kp (m := 0) (by rwa [Kp_zero])) he)
  have main (n : ℕ) (y) (hy : ordq q y = n) :
      q^n * ev f y v = f v * eulerCoeff t (q*δ) n := by
    induction n using Nat.twoStepInduction generalizing y with
    | zero => simp [ev_spherical_unit hv y (by omega)]
    | one =>
      rw [pow_one, spherical_step hf ht hs _ (by omega),
        ev_spherical_unit hv _ (by simp [hy]),hn _ (by simp [hy]), eulerCoeff_one]
      ring
    | more n ih ih' =>
      rw [pow_succ,mul_assoc,spherical_step hf ht hs _ (by omega),eulerCoeff_add_two]
      specialize ih' ((πq q)⁻¹ * y) (by rw [ordq_mul,ordq_inv,ordq_πq]; omega)
      specialize ih ((πq q)⁻¹ * y * (πq q)⁻¹) (by rw [ordq_mul,ordq_mul,ordq_inv,ordq_πq]; omega)
      linear_combination t*ih' - δ*q*ih
  rw [sphW]
  split_ifs with hy
  · rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)),
        mul_comm]
    exact main _ y (by omega)
  rw [mul_zero, hn _ hy]

theorem ps_spherical (α β : X q) {f} (hf : IsWhitt (PS α β) f)
    {v} (hv : v ∈ (PS α β).Fixed (K q)) (y) :
    ev f y v = f v * sphW q (Satake α β) (α (πq q) * β (πq q)) y := by
  have he : q * (ν q * α * β) (πq q) = α (πq q) * β (πq q) := by
    rw [SmChar.mul_apply,SmChar.mul_apply,ν_πq, ← mul_assoc, mul_inv_cancel_left₀]
    exact Nat.cast_ne_zero.mpr q.prop.ne_zero
  rw [← he]
  exact spherical hf hv (ps_T_K hv) (ps_central α β (πq q) v) y

end Kirillov

theorem Whittaker.assemblyStep : Whittaker where
  exists_functional := Generic.exists_functional
  unique h := IsWhitt.unique h.ai
  kirillov h := IsWhitt.kirillov h
  deplete := Kirillov.deplete
  spherical hf _ hv _ _ ht hs := Kirillov.spherical hf hv ht hs
  spherical_ne h _ hf hn _ hv := Kirillov.spherical_ne h hf hn hv
  ps_spherical := Kirillov.ps_spherical
  recurs := Kirillov.recurs
  recurs_dia h _ _ hc _ hf η θ _ hv := Kirillov.recurs_dia h hc hf η θ hv

end OAI.NumberTheory.Transcendence.Modularity.GLq
