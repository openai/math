module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Rotation and visibility for a power picker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} {H : Axes R} {l : Lens} {δ : ℝ}
variable {p : Picker H l δ} {s : Spin}



lemma rot_grid {w : ℝ} {H : HB R w} (L : H.Law) (u t : DyadRoot) (r : ℝ) :
    (H.rot u).push (H.pkt (.ofDyad t) r) = H.pkt (.ofDyad (u*t)) r :=
  L.rot_pkt ..

lemma pull_rot_grid {w : ℝ} {H : HB R w} (L : H.Law) (t : DyadRoot) (r : ℝ) :
    (H.rot t).pull (H.pkt idSite r) = H.pkt (.ofDyad t⁻¹) r := by
  let e : IsoA H.E.gen H.E.gen :=
    ⟨H.rot t, H.rot t⁻¹, by rw [← L.rot_mul, mul_inv_cancel, L.rot_one],
      by rw [← L.rot_mul, inv_mul_cancel, L.rot_one]⟩

  have h := rot_grid L t t⁻¹ r
  rw [mul_inv_cancel] at h
  rw [idSite, ← h]
  exact e.hom_monic.pull_push _

namespace Picker
variable (p : Picker H l δ)

lemma spin_ker (t : DyadRoot) :
    ((H p.y).rot t).push p.pass.ker ≤ p.pass.ker := by
  rw [← Mor.pull_bot p.pass, ← Mor.push_le_iff, ← Mor.seq_push, p.spin, Mor.seq_push]
  simp

lemma spin_gap (L : (H p.y).Law) (u t : DyadRoot) :
    gap ((H p.y).pkt (.ofDyad u) l.h) p.pass.ker ≤
      gap ((H p.y).pkt (.ofDyad t) l.h) p.pass.ker := by
  refine le_trans ?_ (((H p.y).rot (u/t)).gap_push ..)
  rw [rot_grid L, div_mul_cancel]
  exact gap_anti_right (p.spin_ker _) _

lemma wp : 0 < (p.W : ℝ) := Nat.cast_pos.mpr p.wide

variable (L : ∀ {w : ℝ}, 0 < w → (H w).Law)
include L

lemma codim : gap ⊤ p.pass.ker = p.W := by
  rw [← Mor.pull_bot, ← Mor.gap_gc, Mor.push_top, p.epic.range, gap, top_inf_eq,
    Sb.rk_bot, sub_zero, Sb.rk_top]
  exact (L p.wp).rank

lemma reserve_pos : 0 < p.reserve := by
  refine mul_pos ?_ (div_pos (mul_pos l.f_pos l.diff) (by norm_num))
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (p.y / l.h)
  have np := (div_pos p.yp l.pos).trans hn
  let u : Fin n ↪ DyadRoot := Fin.valEmbedding.trans (Infinite.natEmbedding DyadRoot)
  have k := (L p.yp).fill (fun i => .ofDyad (u i)) (fun _ => p.y / n)
    (Toric.Site.ofDyad_injective.comp u.injective) (fun _ => (div_pos p.yp np).le)
    (by simp; field_simp)
  have j : ⊤ ≤ p.pass.ker := by
    rw [← k]
    refine Finset.sup_le fun i _ => le_trans ((L p.yp).mono _
      (show p.y / n ≤ l.h from (div_lt_comm₀ np l.pos).mpr hn |>.le)) ?_
    exact gap_eq_zero.mp (le_antisymm ((p.spin_gap (L p.yp) _ 1).trans h) (gap_nonneg ..))
  exact p.wp.ne' ((p.codim L).symm.trans (gap_eq_zero.mpr j))

end Picker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
