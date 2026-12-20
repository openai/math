module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sprigs
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Teeth
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Tips
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Burin

/-!
# Uniformizers and passive API

Finishing the passive API under the modular-forms input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable [Weighted] {N : ℕ} [NeZero N] {K : Subfield ℂ}

lemma spot_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N)
    {τ} {x : X} (hx : x ∈ based K) (hs : 1 < spot τ x) :
    ∃ t ∈ fiber N K, spot τ t = tint :=
  spot_uniformizer_of_unit ((apart_std hN).wired hK) (apart_std hN).tx_ne hx hs

lemma far_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N) :
    ∃ t ∈ fiber N K, far t = (notch N)⁻¹ := by
  have h := apart_north hN
  have d := apart_std hN
  refine ⟨_, ratio_mem hK h.left h.right d, ?_⟩
  rw [far_ratio h d]
  simp [span2,both,north,east,spanZ_zero,spanZ_one hN]

lemma anchor_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N)
    {a x} (hx : x ∈ based K) (hs : 1 < anchor a x) :
    ∃ t ∈ fiber N K, 0 < anchor a t ∧ anchor a t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, anchor a f = anchor a t ^ i := by
  cases a with
  | none =>
      obtain ⟨t,ht,he⟩ := far_uniformizer hN hK
      refine ⟨t,ht,?_⟩
      rw [anchor, he, inv_pos]
      refine ⟨one_pos.trans (notch_gt N), inv_lt_one_of_one_lt₀ (notch_gt N),
        fun f hf hn => ?_⟩
      obtain ⟨i,hi⟩ := far_range hf hn
      exact ⟨-i, by rw [hi, zpow_neg, inv_zpow, inv_inv]⟩
  | some c =>
      rw [anchor] at hs ⊢
      obtain ⟨t,ht,he⟩ := spot_uniformizer hN hK hx hs
      exact ⟨t,ht, by rw [he]; exact ⟨tint_pos,tint_lt,fun _ _ hn => spot_range _ hn⟩⟩

lemma uniformizer {w} (hw : XPlace w) (hN : 3 ≤ N) (hK : HasRoots K N)
    (h : ∃ f ∈ fiber N K, 1 < w f) :
    ∃ t ∈ fiber N K, t ≠ 0 ∧ w t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, w f = w t ^ i := by
  obtain ⟨x,hx,hs⟩ := h
  obtain ⟨z,γ,e⟩ := agree_anchor N hw
  rw [← not_le, e (mem_fiber.mp hx).1, not_le, turn_apply] at hs
  obtain ⟨u,hu,hp,hl,hr⟩ := anchor_uniformizer hN hK (mem_fiber.mp (sgAct_fiber hK hx γ)).2 hs
  let t := sgAct γ⁻¹ u
  have ht := sgAct_fiber hK hu γ⁻¹
  have tm : t ∈ full N := (mem_fiber.mp ht).1
  have he : turn (anchor z) γ t = anchor z u := by
    rw [turn_apply, show sgAct γ t = u by
      rw [show t = sgAct γ⁻¹ u from rfl, ← sgAct_mul, mul_inv_cancel, sgAct_one]]
  rw [← he] at hp hl
  refine ⟨t,ht,fun h => hp.ne' (by rw [h,map_zero]),(e.lt tm).mpr hl, fun f hf hn => ?_⟩
  obtain ⟨i,hi⟩ := hr _ (sgAct_full hf γ) ((map_ne_zero _).mpr hn)
  refine ⟨i, ?_⟩
  rw [← map_zpow₀, e.eq hf (zpow_mem tm _), map_zpow₀, he, turn_apply, hi]

end FieldChart

lemma Pedestal.nz {b : ℕ} (h : Pedestal b) : NeZero b := ⟨by have := h.large; omega⟩

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

theorem passive [Weighted] : Passive where
  based_fg := based_fg
  jX_mem := jX_mem
  jX_transcendental := jX_transc
  residue hw _ hf := residue hw hf
  nontriv_full := nontriv_full
  uniformizer {w} hw {N} hN {K} hK h := by
    have : NeZero N := ⟨by omega⟩
    exact uniformizer hw hN hK h
  finite_support {f} hf {N} hN := by
    have : NeZero N := ⟨hN.ne'⟩
    exact finite_support N hf
  constant := constant
  gauss_nonarch := gauss_nonarch
  gauss_const := gauss_const
  gauss_value hv _ _ hf := gauss_value hv hf
  haupt_mem hb _ hK := by
    simpa only [inv_inv] using inv_mem (edge_mem hb Edge.inv_haupt hK)
  tips_mem hb _ hK _ hc := tip_mem hb hK hc
  tips_zero := tip_zero
  tips_finite := tip_finite
  cusp_iff hb _ hw := cusp_iff hb hw
  edge_transcendental hb _ ht := (edge_coord hb ht).transc
  polynomial hb _ ht _ hK _ hf h :=
    (edge_coord hb ht).polynomial (mem_fiber.mp (edge_mem hb ht hK)).2 hf h
  rational hb _ ht _ hK _ hf := by
    have := hb.nz
    exact (edge_coord hb ht).rational (mem_fiber.mp (edge_mem hb ht hK)).2 hf
  tips_diff hb _ _ hv hq _ _ hc hd h := tip_diff hb hv hq hc hd h
  gauss_edge hb _ _ hv hq _ ht := by simpa only [one_smul] using edge_safe hb hv hq ht 1
  tooth_mem hb _ hq n _ hK T := by have := hb.nz; exact teeth_mem hb hq n hK T
  tooth_zero hb _ _ n := by have := hb.nz; exact teeth_zero n
  tooth_step hb _ _ n T := by have := hb.nz; exact teeth_step n T
  gauss_tooth hb _ _ hv hq n := by have := hb.nz; exact teeth_gauss hb hq hv n
  tooth_unit hb _ hq n := by have := hb.nz; exact teeth_unit hb hq n

end OAI.NumberTheory.RankCircuits.XL.Analytic
