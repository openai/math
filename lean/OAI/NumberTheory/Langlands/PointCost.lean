module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Separation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Booster.BoostGrade
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.AFExact

/-!
# Test cost inequality
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

theorem IsReading.rk_submod {C : Ac.{0}} [Abel C] {a : C → ℝ} (r : IsReading a)
    {X Y Z W : C} (f : Mor X Z) (g : Mor Y Z) (t : Mor W Z)
    (hf : ∃ i, i ≫ₐ f = t) (hg : ∃ j, j ≫ₐ g = t) :
    rkArrow a t + rkArrow a (bip.desc f g) ≤ rkArrow a f + rkArrow a g := by
  obtain ⟨D,_,F,l,h,rfl⟩ := r
  simp only [rkArrow_read l h, Length.rk]
  rw [← l.modular (F.map f).range, add_comm]
  refine add_le_add (l.sb_mono ?_) (l.sb_mono (le_inf ?_ ?_))
  · rw [bip.desc, F.map_add, F.map_seq, F.map_seq]
    rintro _ ⟨x,rfl⟩
    rw [Mor.add_apply, Mor.seq_apply, Mor.seq_apply]
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
  · rw [← hf.choose_spec, F.map_seq]
    exact Mor.range_seq_le ..
  · rw [← hg.choose_spec, F.map_seq]
    exact Mor.range_seq_le ..

variable {R : Arith} {a : R.C → ℝ} (r : IsReading a) (h : Spectator a)
include r h

namespace PointTest

variable (s t : PointTest R)

private theorem vert :
    rkArrow a (s.f ▷ₐ t.tgt.obj) / a (s.tgt.obj ⊗ₒ t.tgt.obj) = s.via a := by
  rw [h.rkArrow_wr r, h, mul_div_mul_right _ _ t.pos.ne', via_eq]

private theorem hor :
    rkArrow a (s.tgt.obj ◁ₐ t.f) / a (s.tgt.obj ⊗ₒ t.tgt.obj) = t.via a := by
  rw [h.rkArrow_wl r, h.left r, mul_div_mul_left _ _ s.pos.ne', via_eq]

theorem via_meet_left : (s.meet t).via a ≤ s.via a := by
  rw [← vert r h s t, via_eq]
  refine div_le_div_of_nonneg_right ?_ (r.nonneg _)
  change rkArrow a (s.f ⊗ₐ t.f) ≤ _
  exact wl_seq_wr s.f t.f ▸ r.rk_seq_le_right _ _

theorem via_meet_right : (s.meet t).via a ≤ t.via a := by
  rw [← hor r h s t, via_eq]
  refine div_le_div_of_nonneg_right ?_ (r.nonneg _)
  change rkArrow a (s.f ⊗ₐ t.f) ≤ _
  exact wr_seq_wl s.f t.f ▸ r.rk_seq_le_right _ _

theorem polar : (s.meet t).via a + (s.join t).via a ≤ s.via a + t.via a := by
  rw [← vert r h s t, ← hor r h s t, ← add_div, via_eq, via_eq]
  change _ / a (s.tgt.obj ⊗ₒ t.tgt.obj) + _ / a (s.tgt.obj ⊗ₒ t.tgt.obj) ≤ _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (r.rk_submod _ _ _
    ⟨_,wl_seq_wr s.f t.f⟩ ⟨_,wr_seq_wl s.f t.f⟩) (r.nonneg _)

theorem goodCost : (booster R).GoodCost (fun t => t.via a) where
  nonneg s := s.via_nonneg r
  polar s := polar r h s s
  left := via_meet_left r h
  right := via_meet_right r h

end PointTest

omit r h

/-- Numerical behaviour of a grade reading filtered by quotient and sub readings. -/
structure Blend (a b c : R.C → ℝ) : Prop where
  add (X) [IsBundle X] : a X = b X + c X
  lower {X Y} [IsBundle X] [IsBundle Y] (f : Mor X Y) :
    rkArrow b f + rkArrow c f ≤ rkArrow a f
  upper {X Y Z} [IsBundle X] [IsBundle Y] [IsBundle Z] (f : Mor X Y) (g : Mor Y Z) :
    rkArrow a (f ≫ₐ g) ≤ rkArrow b f + rkArrow c g

namespace Blend

open PointTest

variable {b c : R.C → ℝ} (v : Blend a b c) (rb : IsReading b) (hb : Spectator b)
    (rc : IsReading c) (hc : Spectator c)

include r in
theorem via_meet_reduce (s t : PointTest R) : (s.meet t).via a = (s.meet t.reduce).via a := by
  have ep := (R.rightExact_left s.src.obj).map_epic t.f.factor_epic
  have e := r.rk_epic_seq ep (s.f ⊗ₐ t.f.range.incl)
  change rkArrow a (_ ◁ₐ _ ≫ₐ _) = _ at e
  rw [← tMap_seq, Mor.aid_seq, Mor.factor_incl] at e
  exact congrArg (· / a _) e

include v rb hb rc hc in
private theorem bound (s t : PointTest R) (ht : t.f.Monic)
    (M : ℝ) (hs : s.via b ≤ M) (ht' : t.via c ≤ M) :
    rkArrow a (s.f ⊗ₐ t.f) ≤ M * a (s.tgt.obj ⊗ₒ t.tgt.obj) := by
  rw [← wr_seq_wl, v.add, mul_add]
  refine (v.upper _ _).trans (add_le_add ?_ ?_)
  · rw [hb.rkArrow_wr rb, hb, ← mul_assoc]
    have e : R.rk t.src.obj ≤ R.rk t.tgt.obj := by
      have h : ShortExactA t.f t.f.range.proj := ⟨ht,t.f.exact_range,t.f.range.proj_epic⟩
      rw [R.rk_exact h]
      exact le_add_of_nonneg_right (R.rk_nonneg _)
    refine (mul_le_mul_of_nonneg_left e (rb.rk_nonneg _)).trans ?_
    rw [s.rk_eq rb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (rb.nonneg _))
      t.pos.le
  · rw [hc.rkArrow_wl rc, hc.left rc, t.rk_eq rc, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (rc.nonneg _)) s.pos.le

include r h v rb hb rc hc in
theorem merge (pos : 0 < a (tUnit R.C)) :
    (booster R).Merge (fun s => s.via a) (fun s => s.via b) (fun s => s.via c) := by
  have wt (s : PointTest R) : 0 < a s.tgt.obj := by
    rw [(h.probe r).bundle]
    exact mul_pos pos s.pos
  constructor
  · intro s
    refine le_of_mul_le_mul_right ?_ (wt s)
    rw [← s.rk_eq r, v.add, mul_add]
    refine le_trans ?_ (v.lower _)
    rw [s.rk_eq rb, s.rk_eq rc]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (rb.nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right ..) (rc.nonneg _))
  · intro s t
    change (s.meet t).via a ≤ _
    rw [via_meet_reduce r]
    refine le_of_mul_le_mul_right ?_ (wt (s.meet t.reduce))
    rw [← PointTest.rk_eq _ r]
    exact v.bound rb hb rc hc s t.reduce t.reduce_monic _ (le_max_left ..)
      ((t.via_reduce rc).trans_le (le_max_right ..))

end Blend

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.Length

open scoped Ac

/-- Split rank of composite through a filtration of the intermediate term. -/
theorem rk_seq_filter {C : Ac} [Abel C] (l : Length C ℝ) {X Y Z Y' Y'' : C}
    (f : Mor X Y) (g : Mor Y Z) {i : Mor Y' Y} {p : Mor Y Y''} (h : ExactA i p) :
    l.rk (f ≫ₐ g) ≤ l.rk (f ≫ₐ p) + l.rk (i ≫ₐ g) := by
  have e := l.rk_seq_add f p
  rw [← h.range] at e
  have m := l.modular (f.range ⊓ i.range) (i.range ⊓ g.ker)
  have b := add_le_add
    (l.sb_mono (sup_le inf_le_right inf_le_left :
      f.range ⊓ i.range ⊔ i.range ⊓ g.ker ≤ i.range))
    (l.sb_mono (inf_le_inf inf_le_left inf_le_right :
      (f.range ⊓ i.range) ⊓ (i.range ⊓ g.ker) ≤ f.range ⊓ g.ker))
  rw [← rk] at b
  linarith only [b, e, m, l.rk_seq_add f g, l.rk_seq_add i g]

end OAI.NumberTheory.Langlands.Length

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Blend

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- Filtration on bundles gives a blend. -/
theorem of_short {D : Ac.{0}} [Abel D] (l : Length D ℝ)
    {F G H : AF R.C D} (hF : F.RightExact) (hG : G.RightExact) (hH : H.RightExact)
    {i : AT G F} {p : AT F H}
    (e : ∀ X [IsBundle X], ShortExactA (i.app X) (p.app X)) :
    Blend (fun X => l (F X)) (fun X => l (H X)) (fun X => l (G X)) where
  add X _ := (l.add (e X)).trans (add_comm ..)
  lower {X Y} _ _ f := by
    rw [rkArrow_read l hH, rkArrow_read l hG, rkArrow_read l hF,
      ← l.rk_seq_add _ (p.app Y), p.natural, l.rk_epic_seq (e X).epic,
      ← l.rk_seq_monic (G.map f) (e Y).monic,
      ← (e Y).exact.range]
    refine add_le_add le_rfl (l.sb_mono (le_inf ?_ (Mor.range_seq_le ..)))
    rw [i.natural]
    exact Mor.range_seq_le ..
  upper {X Y Z} _ _ _ f g := by
    rw [rkArrow_read l hH, rkArrow_read l hG, rkArrow_read l hF, F.map_seq]
    refine (l.rk_seq_filter _ _ (e Y).exact).trans ?_
    rw [p.natural, ← i.natural, l.rk_epic_seq (e X).epic, l.rk_seq_monic _ (e Z).monic]

variable {a b c : R.C → ℝ} (m : Blend a b c)
include m

theorem div {k : ℝ} (hk : 0 ≤ k) :
    Blend (fun X => a X / k) (fun X => b X / k) (fun X => c X / k) where
  add X _ := by rw [← add_div, m.add]
  lower f := by
    simp only [rkArrow, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (m.lower f) hk
  upper f g := by
    simp only [rkArrow, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (m.upper f g) hk

omit m in
private theorem ext (ra : IsReading a) (rb : IsReading b)
    (e : ∀ X [IsBundle X], a X = b X)
    (f : ∀ {X Y} [IsBundle X] [IsBundle Y] (f : Mor X Y),
      rkArrow a f = rkArrow b f) : a = b := by
  ext X
  obtain ⟨t,g,h⟩ := PointTest.exists_short X
  exact add_left_cancel ((ra.rk_add h.exact h.epic).trans
    ((e _).trans ((rb.rk_add h.exact h.epic).symm.trans (by rw [f]))))

theorem eq_left (ra : IsReading a) (rb : IsReading b) (hz : ∀ X, c X = 0) : a = b := by
  have z {X Y} (f : Mor X Y) : rkArrow c f = 0 := by simp [rkArrow,hz]
  apply ext ra rb
  · intro X _; rw [m.add, hz, add_zero]
  intro X Y _ _ f
  exact le_antisymm (by simpa [z] using m.upper f (aid Y)) (by simpa [z] using m.lower f)

theorem eq_right (ra : IsReading a) (rc : IsReading c) (hz : ∀ X, b X = 0) : a = c := by
  have z {X Y} (f : Mor X Y) : rkArrow b f = 0 := by simp [rkArrow,hz]
  apply ext ra rc
  · intro X _; rw [m.add, hz, zero_add]
  intro X Y _ _ f
  exact le_antisymm (by simpa [z] using m.upper (aid X) f) (by simpa [z] using m.lower f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Blend
