module
public import OAI.NumberTheory.ShaFiniteness.Fee.Proportion
public import OAI.NumberTheory.ShaFiniteness.Fee.Suffix

/-!
# Widening masks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

namespace Fee

def shorten (δ : ℝ) : Option Stamp → Option Stamp
  | none => none
  | some s => if h : δ < s.t then some {s with t := s.t - δ, t_pos := by linarith} else none

end Fee
namespace Square

open Fee
variable {D : Script} (S : Square D) (hm : S.menu = ⊤) (s : S.menu)

include hm in
theorem suffix_len (t : Stamp) (h : t.Thin s.val) :
    len (S.suffix s (some t)) = s.val.width - t.width := by
  let v : S.menu := ⟨t,hm.symm ▸ Menu.mem_top t⟩
  have hv : v.val.Thin s.val := h
  rw [S.suffix_some s hv]
  have a := (S.res s v).rank ⊤
  rw [Hom.map_top, Hom.range_eq_top.mpr (S.res_surjective hv), top_inf_eq] at a
  simpa [eq_sub_iff_add_eq, S.slot_vol, add_comm] using a

include hm
theorem suffix_shorten {δ : ℝ} (hd : 0 ≤ δ) {v} (hv : ∀ t, v = some t → t.Thin s.val) :
    S.suffix s v ≤ S.suffix s (shorten δ v) ∧
      len (S.suffix s (shorten δ v)) - len (S.suffix s v) ≤ δ * s.val.ell := by
  cases v with
  | none => exact ⟨le_rfl, (sub_self _).le.trans (mul_nonneg hd s.val.ell_pos.le)⟩
  | some t =>
    have h := hv t rfl
    rw [shorten, S.suffix_len hm s t h]
    split
    · let v : S.menu := ⟨t,hm.symm ▸ Menu.mem_top _⟩
      let u : S.menu := ⟨{t with t := t.t - δ, t_pos := by linarith}, hm.symm ▸ Menu.mem_top _⟩
      have k : u.val.Thin v.val := ⟨rfl,sub_le_self _ hd⟩
      refine ⟨S.suffix_anti k h, ?_⟩
      rw [S.suffix_len hm s _ (k.trans h)]
      unfold OAI.NumberTheory.RankCircuits.Square.Stamp.width
      simp only [u, h.1]
      exact le_of_eq (by ring)
    · refine ⟨le_top, ?_⟩
      simp [S.slot_vol]
      rw [OAI.NumberTheory.RankCircuits.Square.Stamp.width, h.1]
      exact mul_le_mul_of_nonneg_right (by linarith) s.val.ell_pos.le

theorem web_shorten {ι : Type} [Fintype ι] (b : D.S ⟶ᵢ fixed ι)
    {δ : ℝ} (hd : 0 ≤ δ) {t} (h : ∀ i v, t i = some v → v.Thin s.val) :
    S.web s b t ≤ S.web s b (shorten δ ∘ t) ∧
      len (S.web s b (shorten δ ∘ t)) - len (S.web s b t) ≤ δ * s.val.ell := by
  refine ⟨S.web_mono s b (fun i => (S.suffix_shorten hm s hd (h i)).1),?_⟩
  rw [S.len_web, S.len_web, ← Finset.sum_sub_distrib]
  simp_rw [←sub_mul]
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (S.suffix_shorten hm s hd (h i)).2 (Op.rank_nonneg _)))
  rw [← Finset.mul_sum, Op.sum_rank_block, mul_one]

end Square
end OAI.NumberTheory.ShaFiniteness
