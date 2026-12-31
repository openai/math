module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Post
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.TileBox

/-! Badge-level estimates imply Thin. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp
open scoped _root_.OAI.Analysis.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real


namespace Ticket

open Analysis.Langlands ArithmeticGeometry.Langlands

open TileBox
variable {p : ℕ} [Fact p.Prime]

open Set in
open scoped Pointwise in
lemma zero_thin {B : Pack.Box ℚ_[p]} (h : B.Valid) : Pack.Thin B B.err 0 := by
  intro t sub _
  obtain ⟨z,hz,hsub⟩ := h.double
  apply le_trans _ hz
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨u,hu,_,⟨_,_,rfl⟩,rfl⟩ := sub hx
  simp only [zero_mul, add_zero]
  apply hsub
  exact nsmul_subset_nsmul (Subset.refl B.carrier) h.zero
    (show (1:ℕ) ≤ 64 by decide) (by simpa using hu)

variable [PeriodRings]

open Classical in
def pass (X : Input p) (B : Pack.Box ℚ_[p]) : Badge X :=
  ⟨bits B,bits_pos B,if h : B.Valid then (exists_good h).choose else Classical.ofNonempty⟩

lemma good (X : Input p) {B : Pack.Box ℚ_[p]} (h : B.Valid) : Good (B := B) (pass X B).tile := by
  simp only [pass, dite_eq_left h]
  exact (exists_good h).choose_spec

variable [Scope] [Clock] {X : Input p} {B : ∀ [Tick], Pack.Box ℚ_[p]}

structure GoodScale (B : ∀ [Tick], Pack.Box ℚ_[p]) : Prop where
  valid : Often B.Valid
  tall : Huge (glim B.m)
  slow : Negligible base (glim B.m)⁻¹
  slack : Negligible base (glim (B.err/B.m))

namespace GoodScale

variable (h : GoodScale B)
include h

private lemma narrow (X : Input p) {x : ∀ [Tick], ℝ}
    (hx : Negligible base (glim (x/B.m))) :
    Negligible base (glim (x/(pass X B).weight)) := by
  apply hx.mono (leO_of_abs_le ?_)
  pulse [h.valid] with v
  rw [abs_div, abs_div, abs_of_pos v.pos, abs_of_pos (Badge.weight_pos _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) v.pos (lt_bits B).le

omit [PeriodRings] in
private lemma load {x : ∀ [Tick], ℝ}
    (hx : Negligible base (glim (x/B.m))) (y : ℝ) :
    Negligible base (glim ((x + 4*B.err + y) / B.m)) := by
  simp only [add_div, mul_div_assoc, glim_add, glim_mul, glim_ofNat]
  refine (hx.add ((limited_ofNat _).moderate.mul_negligible h.slack)).add ?_
  simp only [div_eq_mul_inv, glim_mul, glim_inv]
  exact (limited_std y).moderate.mul_negligible h.slow

lemma dust (X : Input p) {x : ∀ [Tick], ℤ_[p]} {cost : ∀ [Tick], ℝ}
    (hx : Often (Pack.Near B cost (lift x))) (hc : Negligible base (glim (cost/B.m))) :
    Dust (pass X B) (modP (pass X B).m x) := by
  refine ⟨cost + 4*B.err + 8*log p, h.narrow X (h.load hc _), ?_⟩
  pulse [hx,h.valid] with near v
  exact (good X v).errors _ _ near

lemma rackup {c : ∀ [Tick], Cartridge X (pass X B).m} {K : ℝ} {d : ℕ}
    (a : Rated K d c) : Rackup K d (pass X B) c where
  toRated := a
  tall := by
    simpa only [one_div] using h.narrow X (x := 1)
      (by simpa only [one_div,glim_inv] using h.slow)
  zero := by
    have hz : Often (Pack.Near B B.err (lift 0)) := by
      pulse [h.valid] with v; rw [map_zero]; exact zero_near v
    simpa only [map_zero] using h.dust X hz h.slack

lemma weight (X : Input p) : Limited (glim ((pass X B).weight / B.m)) := by
  have b : glim (log p) < glim B.m := (limited_std _).lt h.tall
  apply (limited_ofNat 2).of_abs_le
  pulse [b,h.valid] with eq v
  rw [abs_of_pos (div_pos (Badge.weight_pos _) v.pos), div_le_iff₀ v.pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_trans (bits_le v) (by linarith)

lemma recovery {a : ∀ [Tick], ℤ_[p]} {x : ∀ [Tick], ℝ}
    (e : Often (Echo (pass X B) a (x * (pass X B).weight))) (hx : Negligible base (glim x)) :
    ∃ cost : ∀ [Tick], ℝ, glim cost ≺ₙ glim B.m ∧ Often (Pack.Thin B cost (lift a)) := by
  refine ⟨x * (pass X B).weight + 4*B.err + 10*log p, ?_, ?_⟩
  · apply (infinitesimal_div h.tall.pos.ne').mp
    rw [←glim_div]
    apply (h.load _ _).infinitesimal
    simp only [mul_div_assoc, glim_mul]
    exact hx.mul_moderate (h.weight X).moderate
  · pulse [e,h.valid] with echo v
    obtain ⟨z,t,lower⟩ := echo
    apply (good X v).recovery _ _ z t
    exact (exp_le_exp.mpr (sub_le_sub (lt_bits B).le le_rfl)).trans lower

end GoodScale
end Ticket

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
