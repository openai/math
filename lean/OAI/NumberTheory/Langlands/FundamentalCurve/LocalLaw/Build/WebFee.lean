module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Web

/-!
# Concavity along branch rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

/-- Concavity on positive reals. -/
def Roof (f : ℝ → ℝ) :=
  ∀ (q : Fraction) {a b c}, 0 < a → 0 < b → 0 < c → c = (1-q.val)*a + q.val*b →
    (1-q.val)*f a + q.val*f b ≤ f c

theorem Roof.slope {f} (h : Roof f) {a b c} (ha : 0 < a) (k : a < b) (g : b ≤ c) :
    (b-a)*(f c-f a) ≤ (c-a)*(f b-f a) := by
  rcases g.eq_or_lt with rfl|g
  · exact le_rfl
  have u := sub_pos.mpr (k.trans g)
  let q : Fraction := ⟨(b-a)/(c-a), div_pos (sub_pos.mpr k) u,(div_lt_one u).mpr (by linarith)⟩
  have v : q.val*(c-a) = b-a := div_mul_cancel₀ _ u.ne'
  have e := h q ha (ha.trans (k.trans g)) (ha.trans k) (by linarith only [v])
  rw [← v]
  linarith only [mul_le_mul_of_nonneg_left e u.le]

theorem Roof.mono {f} (h : Roof f) {m} (bound : ∀ r, m ≤ f r)
    {a b} (ha : 0 < a) (k : a ≤ b) : f a ≤ f b := by
  rcases k.eq_or_lt with rfl|k
  · exact le_rfl
  by_contra! n
  obtain ⟨c,l⟩ := exists_gt (max b ((b-a)*(f a-m)/(f a-f b)+a))
  obtain ⟨g,j⟩ := max_lt_iff.mp l
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (sub_pos.mpr n)] at j
  linarith only [h.slope ha k g.le,j,
    mul_le_mul_of_nonneg_left (bound c) (sub_pos.mpr k).le]

namespace Web
open UL
variable {W : Web F z}

omit [Fintype I] in
theorem pay_eq (W : Web F z) (t r p c) :
    W.pay t r p c = c - W.fee t r p c := Clip.pay_eq ..

namespace Good
variable (g : W.Good) (t : Tie F z)
include g

theorem roof (p c) : Roof (fun r => W.fee t r p c) := by
  intro q a b r ha hb hr e
  have h := (g.chord t q ha hb hr e).pay (fun n => g.stationary n p)
    (W.here t a) (W.here t b) c c
  unfold here at h
  rw [Chord.base_cross,show (1-q.val)*c + q.val*c = c by ring] at h
  change W.pay t r p c ≤ (1-q.val)*W.pay t a p c + q.val*W.pay t b p c at h
  simp only [pay_eq] at h
  linarith only [h]

theorem fee_mono {a b} (ha : 0 < a) (h : a ≤ b) (p c) :
    W.fee t a p c ≤ W.fee t b p c :=
  (g.roof t p c).mono (fun r => show c - max c 0 ≤ W.fee t r p c by
    rw [sub_le_comm, ← pay_eq]; exact pay_bound ..) ha h

theorem persist {p c a} (ha : a ∈ Ioo (0:ℝ) 1)
    (e : W.fee t a p c = W.fee t 1 p c)
    {r} (h : 1 ≤ r) :
    W.fee t r p c = W.fee t 1 p c := by
  refine le_antisymm ?_ (g.fee_mono t one_pos h p c)
  have s := (g.roof t p c).slope ha.1 ha.2 h
  rw [e, sub_self, mul_zero] at s
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right s (sub_pos.mpr ha.2))

theorem base : Listing F z (W.here t 1) (W.act t 1) :=
  t.xi ▸ g.listing t z (fun _ _ => rfl) t.xi.le

theorem short {a} (ha : a ∈ Ioo (0:ℝ) 1) :
    Listing F (z.set t.x a ha.1) (W.here t a) (W.act t a) := by
  have l := g.listing t _ (z.agree _ _ ha.1) (by rw [Vec.set_eq]; exact ha.2.le)
  rwa [Vec.set_eq] at l

theorem swap_fee {r} (h : 1 ≤ r) (p c) :
    W.fee t.swap r p c = W.fee t r p c := by
  unfold Web.fee Web.act Web.here
  rw [g.swap t h]

theorem swap_pay {r} (h : 1 ≤ r) (p c) :
    W.pay t.swap r p c = W.pay t r p c := by
  rw [pay_eq,pay_eq,g.swap_fee t h]

end Good
end Web
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
