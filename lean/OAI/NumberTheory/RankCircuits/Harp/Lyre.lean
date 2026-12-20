/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Ceiling

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pool

open NSA Growth ScaleSeq EC Igneous

variable {E : Env} {I : Obj.{0}} {g : Scale} (P : Pool E I)

@[internal] def spreadRow (v : Slant I) : Slant (Arpeggio E I) :=
  opack fun b => opack fun ir => plait E (P.rate (ifst ir)) (v b (ifst ir)) (isnd ir)

@[internal] def spread (u : Query E I) : Query E (Arpeggio E I) :=
  .mk (P.spreadRow u.vec) u.test u.rate

@[simp] theorem spreadRow_apply (v b ir) :
    P.spreadRow v b ir = plait E (P.rate (ifst ir)) (v b (ifst ir)) (isnd ir) := by
  standardize; rfl

@[simp] theorem spread_vec (u) : (P.spread u).vec = P.spreadRow u.vec := by standardize; rfl
@[simp] theorem spread_test (u) : (P.spread u).test = u.test := by standardize; rfl
@[simp] theorem spread_rate (u) : (P.spread u).rate = u.rate := by standardize; rfl

@[internal] def projection (ir : Arpeggio E I) : ℝˢ :=
  high E (P.rate (ifst ir)) (isnd ir)

variable {P}

theorem Ready.projection_mod (h : P.Ready g) (ir) : g.Mod (P.projection ir) :=
  (h.fine _).high_mod _

theorem Ready.left_inverse (h : P.Ready g) (v) :
    P.collapseRow (P.spreadRow v) = v := by
  have he (b i) : P.collapseRow (P.spreadRow v) b i = v b i := by
    rw [collapseRow_apply]
    have : stringRow (P.spreadRow v) b i =
        opack (plait E (P.rate i) (v b i)) := by standardize; rfl
    rw [this, unplait_plait E (h.fine i).1]
  standardize with he; exact funext fun b => funext (he b)

theorem Ready.spreadRow_rod (h : P.Ready g) (v) :
    P.expanded.rod (P.spreadRow v) = P.rod v := by
  have := h.small.finite
  rw [← collapseRow_rod,h.left_inverse]

private theorem identity {q} (h : Fine E g q) (z : ℤˢ) (r : Rung E) (m : ℝˢ) :
    hsqrt (octaveTotal E q 0) / m * plait E q z r =
      high E q r * (hsqrt q / m * z) +
      hsqrt (octaveTotal E q 0) / m * burr E q z r := by
  unfold high burr
  split
  · rw [rho,ratio_of_peak ‹_›]
    have ne : hsqrt q ≠ 0 := by trop
    field_simp
    ring
  · ring

theorem Ready.spread_shape (h : P.Ready g) (u b ir) :
    P.expanded.shape (P.spread u) b ir =
      P.projection ir * P.shape u b (ifst ir) +
        P.expanded.factor u.rate ir *
          burr E (P.rate (ifst ir)) (u.vec b (ifst ir)) (isnd ir) := by
  simp only [shape,spread_rate,spread_vec,spreadRow_apply,projection,factor,expanded_rate]
  exact identity (h.fine _) _ _ _

theorem Ready.spread_clear (h : P.Ready g) {u} (c : P.Clear g u) :
    P.expanded.Clear g (P.spread u) := by
  refine ⟨⟨by simpa using c.fine, by simpa using c.priced, fun b ir => ?_⟩,
      by simpa using c.literal⟩
  rw [h.spread_shape]
  apply ((h.projection_mod ir).mul (c.mod _ _)).add
  by_cases l : Literal E (P.rate (ifst ir))
  · rw [burr_literal l, mul_zero]; trop
  rw [factor,expanded_rate]
  exact ((h.fine _).amplitude _ c.literal l).mul (burr_mod E g _ _ _)

theorem Ready.spread_approx (h : P.Ready g) {u : Query E I} (hu : gravel ≺ₐ[g.v] u.rate)
    (b ir) : P.expanded.shape (P.spread u) b ir =ₐ[g.v]
      P.projection ir * P.shape u b (ifst ir) := by
  rw [h.spread_shape,factor,expanded_rate]
  by_cases l : Literal E (P.rate (ifst ir))
  · rw [burr_literal l, mul_zero,add_zero]; trop
  · trop [(h.fine _).total_mod l,(h.fine (ifst ir)).total,
      burr_mod E g (P.rate (ifst ir)) (u.vec b (ifst ir)) (isnd ir)]

end OAI.NumberTheory.RankCircuits.Harp.Pool
