module

public import OAI.NumberTheory.ShaFiniteness.FS.Eval
public import OAI.NumberTheory.ShaFiniteness.FS.PassEv

/-!
# Slot degree inequality

The critical-width degree of a realized cut is bounded below by
ν times vertical degree, including after charging by a valid history.

For optimizers this follows by subdivision. Then use heavy approximation
and upper semicontinuity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS

variable {S : FS D} {B : S.tape.Hist} {X : S.tape.Cut} {a w : ℝ}

open Topology

theorem telescope (P : S.tape.Cut → Prop) (hP : ∀ a, P (S.tape.hn B a))
    (f : S.tape.Cut → ℝ) (c : ℝ)
    (h : ∀ a b x y, S.tape.Opt B a x → S.tape.Opt B b y → P x → P y → x ≤ y → a ≤ b →
      f x - f y ≤ c * (b-a) * (len y - len x))
    {a b x y} (ox : S.tape.Opt B a x) (oy : S.tape.Opt B b y)
    (px : P x) (py : P y) (le : x ≤ y) (ab : a ≤ b) : f x ≤ f y := by
  have aux (n : ℕ) : f x - f y ≤ c * (b-a) * (len y - len x) / 2^n := by
    induction n generalizing a b x y with
    | zero => simpa using h a b x y ox oy px py le ab
    | succ n ih =>
      rcases ab.eq_or_lt with rfl|lt
      · simpa using h a a x y ox oy px py le ab
      have oz := S.tape.opt_hn B ((a+b)/2)
      have l : a < (a+b)/2 := by linarith
      have r : (a+b)/2 < b := by linarith
      rw [pow_succ]
      linear_combination ih ox oz px (hP _) (ox.mono oz l) l.le +
        ih oz oy (hP _) py (oz.mono oy r) r.le
  exact sub_nonpos.mp (ge_of_tendsto'
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) aux)


theorem price_view_modify (hx : S.Good X) (s) (hg : (S.slot s).Good (S.view s X))
    (w w') (L : (S.slot s).Bases) (h) :
    (((S.slot s).can w').modify L h).price (S.view s X) =
    (((S.slot s).can w).modify L h).price (S.view s X) +
      s.val.nu * (w' - w) * len X := by
  rw [(S.slot s).price_width_modify (S.tie.cal_view s hx) hg w,
    S.tie.len_view s hx, ← s.val.rate_mul]
  ring

theorem price_view_width (hx : S.Good X) (s) (hg : (S.slot s).Good (S.view s X))
    (w w') :
    (S.charged B s w').price (S.view s X) =
    (S.charged B s w).price (S.view s X) + s.val.nu * (w' - w) * len X :=
  S.price_view_modify hx s hg w w' _ (S.bases_fin B s)

namespace Valid
variable (H : S.Valid B)
include H

theorem ready : S.Ready S.Good S.view B :=
  ⟨H.current,H.small,H.fine.imp fun _ => Fine.ev_sat⟩

theorem quote (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (s : S.menu) (hw : a + s.val.width ≤ w) :
    (S.charged B s w).Quote (S.view s X) 0 := by
  rw [← H.ev_sec_opt hx ox s hw]
  exact H.ready.quote_sec s X w

private theorem good_opt (hx : S.Fine X) (ox : S.tape.Opt B a X) (s) :
    (S.slot s).Good (S.view s X) :=
  (S.good_charged _ _ _).mp (H.quote hx ox s le_rfl).good

/-- Monotonicity of the excess degree. -/
theorem price_mono {b Y} (hx : S.Fine X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (oy : S.tape.Opt B b Y) (le : X ≤ Y) (ab : a ≤ b) (s : S.menu) :
    (S.charged B s s.val.width).price (S.view s X) - s.val.nu * S.tape.deg B X ≤
    (S.charged B s s.val.width).price (S.view s Y) - s.val.nu * S.tape.deg B Y := by
  refine telescope S.Fine H.fine_hn
    (fun Z => (S.charged B s s.val.width).price (S.view s Z) - s.val.nu * S.tape.deg B Z)
    s.val.nu ?_ ox oy hx hy le ab


  intro a b x y ox oy px py le _
  have q := (H.quote py oy s le_rfl).le_zero ((S.tie.view_le_view s px.good py.good).mpr le)
    ((S.good_charged _ _ _).mpr (H.good_opt px ox s))
  rw [S.price_view_width px.good s (H.good_opt px ox s) s.val.width,
      S.price_view_width py.good s (H.good_opt py oy s) s.val.width] at q
  linear_combination q + mul_le_mul_of_nonneg_left (ox.bound py.small) s.val.nu_pos.le


private theorem price_opt (hx : S.Fine X) (ox : S.tape.Opt B a X) (s : S.menu) :
    s.val.nu * S.tape.deg B X ≤ (S.charged B s s.val.width).price (S.view s X) := by
  have bp : (S.charged B s s.val.width).price (S.view s ⊥) = 0 := by
    rw [S.view_bot]
    exact Bundle.price_bot _
  rcases le_or_gt 0 a with ha|ha
  · simpa only [bp,Tape.deg_bot,mul_zero,sub_zero,sub_nonneg] using H.price_mono S.fine_bot (S.tape.opt_bot B) hx ox bot_le ha s
  · obtain rfl : X = ⊥ := bot_unique (ox.mono (S.tape.opt_bot B) ha)
    rw [bp]; simp

theorem deg (hx : S.Fine X) (s : S.menu) :
    ↑(s.val.nu * S.tape.deg B X) ≤ (S.charged B s s.val.width).deg (S.view s X) := by
  obtain ⟨m,a,Y,d,hY,_,hd,h⟩ := S.heavy H hx
  by_contra! k
  obtain ⟨r,hr,kr⟩ := exists_between k
  lift r to ℝ using (bot_le.trans_lt hr).ne'
  refine hr.not_ge (((S.charged B s s.val.width).usc r).mem_of_tendsto
    ((S.tie.continuousOn s _ hx.good).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hY,Eventually.of_forall fun i => (h i).2.2.1.good⟩)) ?_)
  filter_upwards [(hd.const_mul s.val.nu).eventually_const_lt (WithBot.coe_lt_coe.mp kr)]
    with i hi
  obtain ⟨_,Hi,pi,ei,di⟩ := h i
  have oi : S.tape.Opt (m i :: B) (a i) (Y i) := ei.symm ▸ S.tape.opt_hn _ _
  have gi := Hi.good_opt pi oi s
  change ↑r ≤ (S.charged B s s.val.width).deg (S.view s (Y i))
  rw [((S.good_charged B _ _).mpr gi).price, WithBot.coe_le_coe]
  refine hi.le.trans ((mul_le_mul_of_nonneg_left di s.val.nu_pos.le).trans
    ((Hi.price_opt pi oi s).trans ?_))
  exact (S.price_bite S.view B s (m i) _ gi).ge.trans'
    (le_add_of_nonneg_right (H.current.bite_nonneg s (m i) _))

end Valid

theorem Fine.good_view (hx : S.Fine X) (s) : (S.slot s).Good (S.view s X) :=
  (S.good_charged [] s s.val.width).mp (bot_lt_iff_ne_bot.mp
    ((WithBot.bot_lt_coe _).trans_le (S.valid_nil.deg hx s)))

theorem Valid.price (H : S.Valid B) (hx : S.Fine X) (s : S.menu) :
    s.val.nu * S.tape.deg B X ≤ (S.charged B s s.val.width).price (S.view s X) := by
  have h := H.deg hx s
  rwa [((S.good_charged B _ _).mpr (hx.good_view s)).price, WithBot.coe_le_coe] at h

end FS
end OAI.NumberTheory.ShaFiniteness
