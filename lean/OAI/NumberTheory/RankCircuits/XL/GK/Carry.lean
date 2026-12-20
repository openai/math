module

public import OAI.NumberTheory.RankCircuits.XL.GK.Reading
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Rational

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N M n : ℕ} [NeZero N] [NeZero M] {p : Primes} {w w' : V p} {b : ℂ}

lemma Reading.map (h : Reading N n w b) (σ : ℂ →+* ℂ) (t : X → X)
    (ht : ∀ f r, (qxp (t f)).coeff r = σ ((qxp f).coeff r))
    (hw : ∀ f, Rep p.val w f → Rep p.val w' (t f)) :
    Reading N n w' (σ b) := by
  obtain ⟨L,hL,G,hg,⟨f,hf,e⟩,fl⟩ := h
  obtain ⟨E,hE,hs⟩ := field_image L σ
  refine ⟨E,hE,PowerSeries.map σ G,ink_map σ hs hg, ⟨_,hw f hf,?_⟩,?_⟩
  · ext r
    rw [← map_pow,← map_pow,puff_map,map_pow,ht,e]
  · rw [← map_pow]
    exact fl.map σ fun x hx => mem_stock.mpr
      ⟨hs _ (mem_stock.mp hx).1,atP_map σ (mem_stock.mp hx).2⟩

lemma Reading.expand (h : Reading N n w b) (d : ℕ+) :
    Reading (N*d) (n*d) w b := by
  obtain ⟨L,hL,G,hg,⟨f,hf,e⟩,fl⟩ := h
  refine ⟨L,hL,_,ink_expand hg d.val d.pos.ne', ⟨_,hf,?_⟩, ?_⟩
  · rw [puff_expand,e]
  · rw [← map_pow]
    exact fl.expand _ _


lemma puff_phase (t : ℚ) (G : ℂ⟦X⟧) (r : ℚ) :
    (puff N (rescale (phase t N : ℂ) G)).coeff r =
      Complex.exp (2*Real.pi*Complex.I*t*r) * (puff N G).coeff r := by
  by_cases h : ∃ i : ℕ, r = i/N
  · obtain ⟨i,rfl⟩ := h
    rw [puff_coeff,puff_coeff,coeff_rescale, phase,Units.val_mk0,
      ← Complex.exp_nat_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    congr 2
    ring
  · rw [puff_out _ h,puff_out _ h,mul_zero]

lemma Reading.line (h : Reading N n w b) {g : Auto.QG} {a t : ℚ}
    (hg : FieldChart.Line g⁻¹ a t) (d : ℕ+) (hd : a/N = (d:ℚ)/M)
    (hw : ∀ f, Rep p.val w f → Rep p.val w' (ratAct g f))
    (hz : (phase t N : ℂ)^n = 1) (hn : n ≠ 0) :
    Reading M (n*d) w' b := by
  obtain ⟨L,hL,G,hG,⟨f,hf,e⟩,fl⟩ := h
  obtain ⟨E,hE,hle,hz',_⟩ := adjoin_root L hn (x:=(phase t N : ℂ))
    (hz.symm ▸ one_mem L)
  have hz'' : (phase t N : ℂ) ∈ stock E p :=
    mem_stock.mpr ⟨hz', atP_pow hn (hz.symm ▸ one_mem _)⟩
  have he : G ∈ ink E.toSubring := ink_mono hle hG
  refine ⟨E,hE,_,ink_expand (ink_rescale hz' he) d.val d.pos.ne', ⟨_,hw f hf,?_⟩,?_⟩
  · ext r
    rw [← mul_div_cancel₀ r hg.pos.ne',
      ← map_pow, ← map_pow, ← map_pow,hg.coeff,
      puff_expand_coeff hg.pos.ne' d hd,puff_phase,map_pow,e]
  · rw [← map_pow,← map_pow]
    have f' := (fl.widen (stock_mono p hle)).rescale hz''
    rw [hz,one_mul] at f'
    exact f'.expand _ _

end OAI.NumberTheory.RankCircuits.XL.GK
