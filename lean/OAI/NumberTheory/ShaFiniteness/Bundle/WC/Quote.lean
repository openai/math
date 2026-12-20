module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Modify
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Grade

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Quotient lower bounds

Slope lower bounds for every quotient of a cut. One may also
allow a fixed error, independent of quotient length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle

open Filter OAI.NumberTheory.HeckeWeil.AR Stage Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

structure Quote (A : W.Bundle) (X : A.obj.Cut) (c : ℝ) (err : ℝ := 0) : Prop where
  good : A.Good X
  le {Y} : Y ≤ X → A.Good Y → c * (len X - len Y) - err ≤ A.price X - A.price Y

variable {A B : W.Bundle} {X Y : A.obj.Cut} {c c' e e' : ℝ}

omit [W.Sound] in
theorem Semistable.quote_err (h : A.Semistable) (hx : A.Good X) :
    A.Quote X 0 (-A.price X) := by
  refine ⟨hx, fun {Y} _ hy => ?_⟩
  have hY := h.le Y
  rw [hy.price, ← WithBot.coe_zero, WithBot.coe_le_coe] at hY
  linarith

omit [W.Sound] in
theorem Semistable.quote (h : A.Semistable) (hx : A.Neutral X) :
    A.Quote X 0 := by simpa [hx.price] using h.quote_err hx.good

namespace Quote

omit [W.Sound] in
theorem mono_err (h : A.Quote X c e) (he : e ≤ e') : A.Quote X c e' :=
  ⟨h.good, fun h₁ h₂ => (sub_le_sub_left he _).trans (h.le h₁ h₂)⟩


omit [W.Sound] in
theorem mono (h : A.Quote X c e) (hc : c' ≤ c) : A.Quote X c' e :=
  ⟨h.good, fun h₁ h₂ => (sub_le_sub_right (mul_le_mul_of_nonneg_right hc
    (sub_nonneg.mpr (len_mono h₁))) _).trans (h.le h₁ h₂)⟩

theorem price (h : A.Quote X c e) : c * len X - e ≤ A.price X := by
  simpa using h.le bot_le A.good_bot

omit [W.Sound] in
theorem err_nonneg (h : A.Quote X c e) : 0 ≤ e := by simpa using h.le le_rfl h.good

omit [W.Sound] in
theorem le_zero (h : A.Quote X c) (hle : Y ≤ X) (hy : A.Good Y) :
    c * (len X - len Y) ≤ A.price X - A.price Y := by simpa using h.le hle hy

/-- Paying for an additional layer. -/
theorem add_le (h : A.Quote X c e) (hy : A.Good Y) :
    c * (len (Y ⊔ X) - len Y) - e ≤ A.price (Y ⊔ X) - A.price Y := by
  have k := A.supermod Y X
  rw [hy.price,h.good.price,(hy.inf h.good).price,(hy.sup h.good).price,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at k
  rw [show len (Y ⊔ X) - len Y = len X - len (Y ⊓ X) by linarith [len_val Y X]]
  exact (h.le inf_le_right (hy.inf h.good)).trans (by linarith)


theorem sup_err (h : A.Quote X c e) (k : A.Quote Y c e') : A.Quote (X ⊔ Y) c (e+e') := by
  refine ⟨h.good.sup k.good, fun {Z} hz hg => ?_⟩
  have i := k.add_le (hg.sup h.good)
  rw [sup_assoc, sup_eq_right.mpr hz] at i
  linarith [h.add_le hg]

theorem sup (h : A.Quote X c) (k : A.Quote Y c) : A.Quote (X ⊔ Y) c := by
  simpa using h.sup_err k

theorem map_fee (h : A.Quote X c e) {f k} (hf : A.Fee B f k) :
    B.Quote (f.map X) c (e+k) := by
  refine ⟨hf.rational.map h.good, fun {U} hu hg => ?_⟩
  obtain ⟨hs,hp⟩ := hf.rational.grade h.good hg
  have i := hf.grade X U
  rw [h.good.price, hg.price, hs.price, hp.price, sup_eq_left.mpr hu,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at i
  have r := f.len_grade X U
  rw [sup_eq_left.mpr hu] at r
  rw [show len (f.map X) - len U = len X - len (X ⊓ f.comap U) by linarith]
  linarith [h.le inf_le_left hs]

theorem map (h : A.Quote X c e) {f} (hf : A.Integral B f) :
    B.Quote (f.map X) c e := by simpa using h.map_fee hf


/-- Restore finitely many lattices. -/
theorem restore {L : A.Bases} {hl} (h : (A.modify L hl).Quote X c e)
    (F : Finset V) (hz : ∀ v ∉ F, L v = A.base v)
    (d : V → ℝ) (hd : ∀ v ∈ F, L v ≤ (A.base v).down (d v)) :
    A.Quote X (c + ∑ v ∈ F, wt v * d v) e := by
  have hx := (A.good_modify ..).mp h.good
  refine ⟨hx, fun {Y} hle hy => ?_⟩
  have p {U} (hu : A.Good U) :
      (A.modify L hl).price U = A.price U +
        ∑ v ∈ F, wt v * (A.red v U).idx (L v) (A.base v) := by
    apply Bundle.price_eq
    rw [deg_modify_sum A L hl F hz, hu.price, WithBot.coe_add]
  have i := h.le hle ((A.good_modify ..).mpr hy)
  rw [p hx, p hy] at i
  have k : (∑ v ∈ F, wt v * d v) * (len X - len Y) ≤
        (∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) -
        (∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← mul_sub, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (W.pos v).le


    have m := Sub.idx_mono (A.red_mono v hle) (hd v hv)
    have e U :
        (A.red v U).idx (L v) (A.base v) =
          - (A.red v U).idx ((A.base v).down (d v)) (L v) - len U * d v := by
      rw [Sub.idx_comm, ← (A.red v U).idx_add _ ((A.base v).down (d v)),
        Sub.idx_down, A.rank_red]
      ring
    rw [e,e]
    linarith
  linarith

end Quote

theorem quote_bot (A : W.Bundle) (c) : A.Quote ⊥ c :=
  ⟨A.good_bot, fun h _ => by rw [le_bot_iff.mp h]; simp⟩

theorem quote_top_sub {X} (h : A.Good X) (c e) :
    (A.sub X h).Quote ⊤ c e ↔ A.Quote X c e := by
  constructor
  · intro hx
    simpa using hx.map (A.integral_incl X h)
  · intro hx
    refine ⟨(A.sub X h).good_top, fun {Y} _ hy => ?_⟩
    have g := (A.good_sub X h _).mp hy
    have k := hx.le (le_trans (X.incl.map_le_range _) (by simp)) g
    rw [Obj.Hom.len_map_of_injective X.incl_injective] at k
    have p : (A.sub X h).price Y = A.price (X.incl.map Y) := by
      apply Bundle.price_eq; rw [A.deg_sub, g.price]
    rw [p, Bundle.price_top, Bundle.mass_sub,
      show len (⊤ : (A.sub X h).obj.Cut) = len X from X.vol_sub]
    exact k

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
