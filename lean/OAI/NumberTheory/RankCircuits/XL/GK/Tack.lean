module

public import OAI.NumberTheory.RankCircuits.XL.GK.Canvas
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Proper

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {L : Subfield ℂ} [NumberField L] {x : X} {N : ℕ} [NeZero N]
variable [Weighted]

lemma primitive_denominator (hx : Light x) (hb : x ∈ based L) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ r, IsIntegral ℤ (d*((qxp x).coeff r)) := by
  classical
  obtain ⟨s,hs,h⟩ := hx.coeff_fin
  let f (z : ↥s) : L := ⟨z.val, by
    obtain ⟨i,e⟩ := hs z.property
    rw [← e]; exact mem_based.mp hb _⟩
  obtain ⟨d,hd,he⟩ := exists_integral_multiples ℤ ℚ (s.attach.image f)
  refine ⟨d,hd,fun r => ?_⟩
  specialize h r
  generalize (qxp x).coeff r = z at *
  induction h using Submodule.span_induction with
  | zero => rw [mul_zero]; exact isIntegral_zero
  | add _ _ _ _ hx hy => rw [mul_add]; exact hx.add hy
  | smul _ _ _ hx => rw [zsmul_eq_mul,mul_left_comm]; exact (isIntegral_intCast _).mul hx
  | mem y hy =>
    have b := (he (f ⟨y,hy⟩) (Finset.mem_image_of_mem _ (by simp))).map L.subtype.toIntAlgHom
    rwa [zsmul_eq_mul,map_mul,map_intCast] at b

private lemma thin (hx : x ∈ fiber N L) (hl : Light x) (q : Primes) :
    qxp x ∈ Subfield.closure (port N (stock L q)).range := by
  obtain ⟨d,hd,h⟩ := primitive_denominator hl hx.2
  obtain ⟨s,e⟩ := reads hx.1
  have hp : C (d:ℂ) * s.powerSeriesPart ∈ ink (stock L q) := by
    refine mem_ink.mpr fun i => ?_
    rw [coeff_C_mul,LaurentSeries.powerSeriesPart_coeff,← e.coeff]
    exact mem_stock.mpr
      ⟨mul_mem (intCast_mem ..) (mem_based.mp hx.2 _), atP_of (h _)⟩
  rw [e, ← s.single_order_mul_powerSeriesPart, map_mul]
  apply mul_mem
  · rw [RatFunc.single_zpow,map_zpow₀]
    apply zpow_mem
    refine Subfield.subset_closure ⟨PowerSeries.X,?_⟩
    rw [port,RingHom.comp_apply,map_X,puff_apply,coe_X]
  · have ne' : (d:Series) ≠ 0 := by
      rw [← map_intCast (HahnSeries.C (Γ:=ℚ) (R:=ℂ)),map_ne_zero]
      exact_mod_cast hd
    rw [← puff_apply, ← mul_div_cancel_left₀ (puff N _) ne']
    obtain ⟨a,ha⟩ := hp
    refine div_mem (Subfield.subset_closure ⟨a,?_⟩) (intCast_mem ..)
    rw [port, RingHom.comp_apply,ha,map_intCast,map_mul,map_intCast]

theorem tack : Canvas where
  horizontal {N} hn _ _ hL v h _ f hf := by
    have : NeZero N := ⟨by omega⟩
    exact hf.val_ring hL v h f
  frac _ _ _ _ q _ hx := by
    obtain ⟨a,ha,b,hb,la,lb,_,rfl⟩ := fiber_light hx
    rw [map_div₀]
    have h := div_mem (thin ha la q) (thin hb lb q)
    rw [Subfield.mem_closure_iff,Subring.closure_eq] at h
    obtain ⟨_,⟨A,rfl⟩,_,⟨B,rfl⟩,e⟩ := h
    rw [← e]
    by_cases zero : B = 0
    · rw [zero,map_zero,div_zero]
      exact ⟨0,1,one_ne_zero,by rw [zero_mul,map_zero]⟩
    exact ⟨A,B,zero,div_mul_cancel₀ _ ((map_ne_zero_iff _ port_inj).mpr zero)⟩

end OAI.NumberTheory.RankCircuits.XL.GK
