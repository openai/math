/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Glint

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Por Velo Stairs MeasureTheory Arena St

namespace Slope

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

private lemma cross_bound (c : Car V) (S R : Slope V)
    (pos : 0 ≤ S.flag.npair R.flag)
    {t r : ℝ} (pt : 0 ≤ t) (pr : 0 ≤ r) :
    (sts ((G.ofReal t • S.flag.unitPt).d (G.ofReal r • R.flag.unitPt)))^2 ≤
      (t^2 + r^2) * square G := by
  rw [add_mul, ← S.shine c]
  nth_rw 2 [S.shine c]
  rw [← R.shine c]
  shadow_part G.R at pt
  shadow_part G.R at pr
  have u := Focus.scaled S.ui t
  have w := Focus.scaled R.ui r
  shadow_part G.R [(u.trans w.symm).bdd (by trop [c.focus.mass]),
    c.focus.norm_bdd S.ui,c.focus.norm_bdd R.ui]
  rw [Pt.d_sq,Pt.norm_smul,Pt.norm_smul,Pt.smul_pair,Pt.pair_smul,
      max_eq_left pt, max_eq_left pr,mul_pow,mul_pow]
  exact .of_le (sub_le_self _ (mul_nonneg (by norm_num)
    (mul_nonneg pt (mul_nonneg pr pos))))


namespace Glint

variable {S R : Slope V} {c : Car V} {f g : Label} {t r : ℝ} {X Y : V.Flag}
variable (a : S.Glint c f t X) (b : R.Glint c g r Y)
  (s : S.Silent c) (l : R.Silent c)
  (pos : 0 ≤ S.flag.npair R.flag)
include a b s l pos

lemma cross :
    ∃ v, HasSt (X.nd Y ^ 2) v ∧
      v ≤ (∫ z, (f z - g z)^2 ∂c.law) + (t^2+r^2) * square G := by
  refine ⟨_,a.seen.D b.seen, ?_⟩
  apply (Focus.D_push_le _ _ _ _).trans
  rw [Focus.scaled_beta S.ui a.nn, Focus.scaled_beta S.ui a.nn,
      Focus.scaled_beta R.ui b.nn, Focus.scaled_beta R.ui b.nn,
      s a.pl,s b.pl,l a.pl,l b.pl,
      (c.plane.distance a.pl b.pl).val]
  simp only [mul_zero,sub_zero,add_zero]
  exact add_le_add le_rfl (cross_bound c S R pos a.nn b.nn)



lemma polar {Z : V.Flag} (z : c.Seen 0 Z) :
    G.ofReal (∫ z, f z * g z ∂c.law) ≤ₐ[2]
      (Z.nd X^2 + Z.nd Y^2 - X.nd Y^2)/2 := by
  obtain ⟨v,h,k⟩ := a.cross b s l pos
  have h₁ := (S.base c z).nd_sq a s
  have h₂ := (R.base c z).nd_sq b l
  refine ((HasSt.ofReal _ _).le ((((h₁.add h₂).sub h).div (HasSt.ofNat 2) (by norm_num)))).mp ?_
  have i := (c.plane.distance z.pl a.pl).integrable
  have j := (c.plane.distance z.pl b.pl).integrable
  have k' := (c.plane.distance a.pl b.pl).integrable
  have e := integral_sub (i.add j) k'
  have q := integral_add i j
  have p : (∫ z, (0-f z)^2 + (0-g z)^2 - (f z-g z)^2 ∂c.law) =
      2 * (∫ z, f z * g z ∂c.law) := by
    rw [← integral_const_mul]; congr 1; ext; ring
  have e' := p.symm.trans (e.trans (congrArg (· - _) q))
  linear_combination (norm := (apply le_of_eq; ring1!)) (k + e') / 2

end Glint


lemma pair_nonneg (S R : Slope V)
    (h : ∀ r t, StairFrac r → StairFrac t →
      G.res r*G.res t*V.dim ≤ V.dim - (S.tail r ⊔ R.tail t).dim) :
    0 ≤ S.flag.npair R.flag := by
  rw [Flag.npair_eq,S.follows.pair]
  apply div_nonneg _ V.volumeUnit_pos.le


  refine (avg_const _).symm.le.trans
    (avg_mono ?_ (by legal) (S.follows.profile_legal _))
  intro i
  rw [profile,R.fairFlag.tr,mul_zero,sub_zero,R.follows.moment]
  refine (avg_const _).symm.le.trans (avg_mono ?_)
  intro j
  have e := (S.tail (frac i)).dim_inf_add_sup (R.tail (frac j))
  rw [S.fair (part i), R.fair (part j)] at e
  rw [wish_eq, S.fair (part i)]
  linear_combination h _ _ (part i) (part j) - e

end Slope
end OAI.NumberTheory.RankCircuits.Collision
