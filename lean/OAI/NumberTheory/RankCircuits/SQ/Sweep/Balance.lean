/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Objective
public import OAI.NumberTheory.RankCircuits.SQ.Meter.Clamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]

variable (u : q.Run) (d : I → q.game.D)

def roster : q.Cards := fun i => u.answer i (d i)

/-- Horizontal (weft) swing for a response.
Here `d` is a single draw. -/
def horizontal (i) (e : q.game.D) :=
  (q.circle i).swing (q.web i (u.x.T i)) (q.web i (u.answer i e))

theorem hor_bound (i e) : |u.horizontal i e| ≤ q.r i :=
  (q.circle i).swing_bound ..

def thrust :=
  q.κ * u.Z.ntr + ∑ i, q.α i * q.ν i * u.horizontal i (d i)

omit [Soundness] in
private theorem norm_shift {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    (X : V.Flag) (t) (m : G.Mod t) :
    (X.shift t m).nnorm ^ 2 ≤ X.nnorm ^ 2 + 2*G.res t*X.ntr + G.res t ^ 2 := by
  have l : G.res t ^ 2 * V.unitView.mass ≤ G.res t ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) V.mass_unitView_le
  refine le_trans ?_ (add_le_add le_rfl l)
  rw [Flag.nnorm,Flag.nnorm,Flag.ntr,Flag.unitPt_shift,
    ← Arena.Pt.pair_self, Arena.Pt.shift_pair, Arena.Pt.pair_shift,
    Arena.Pt.tr_shift, Arena.Pt.pair_self]
  exact le_of_eq (by ring)

private theorem tilt (t : ℝˢ) (m : z.G.Mod t) :
    q.objective u.x.T (u.Z.shift t m) (fun i => (u.roster d i).shift t m)
      ≤ q.objective u.x.T u.Z (u.roster d) + z.G.res t * u.thrust d +
        z.G.res t ^ 2 / 2 * (q.κ + ∑ i, q.α i * q.ν i) := by
  let w i := q.α i * q.ν i
  let h i V := huber (q.web i V) (q.web i (u.x.T i)) (q.r i)
  let c := z.G.res t
  let V := u.roster d
  have cards :
      (∑ i, w i * h i ((V i).shift t m))
        ≤ (∑ i, w i * h i (V i)) +
          c * (∑ i, w i * u.horizontal i (d i)) +
          c^2/2 * (∑ i, w i) := by
    focus_sum; intro i
    rw [mul_left_comm c, mul_comm (c^2/2), ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold w; xrtrop only [q.α_ok i,q.ν_ok i])
    unfold h web
    rw [Station.weave_shift]
    exact (q.circle i).tilt _ _ t m
  rw [objective,base,k.height_shift]
  refine le_trans (add_le_add
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_shift u.Z t m) q.speeds.pos.le)
      (by norm_num))) cards) ?_
  unfold objective base thrust w h V c
  exact le_of_eq (by ring)

variable [Tight]

private theorem first_order (p : u.Paid) (t : z.G.R) (lt : |t| ≤ 1) :
    0 ≤ₐ[k.g.v] (t * u.thrust d + t^2/2 * (q.κ + ∑ i, q.α i * q.ν i)).val := by
  have small : k.f.Mod t := by xrtrop only [lt]
  have le : q.stop + |t.val| ≤ q.A := by xrtrop only [q.room,lt]
  have team := u.team p d
  have shifted : q.Team (u.Z.shift t t.mod)
      (fun i => (u.roster d i).shift t t.mod) := {
    box := (u.box.shift ..).mono le
    fixed :=
      ⟨u.fits.shift small,fun s => by rw [Flag.cut_shift]; exact team.fixed.cut _⟩
    boxed i := ((u.answer_box i (d i)).shift ..).mono le
    portrait i := (team.portrait i).shift small }
  change q.Team _ (u.roster d) at team
  have tilt := u.tilt d t t.mod
  rw [Scale.res_val] at tilt
  xrtrop -triggers only [tilt,u.optimal p team shifted 0 le_rfl zero_le_one]

omit [Soundness] [Tight] in
private theorem critical (k : Setup z) (a b : z.G.R) (m : k.g.Mod b)
    (h : ∀ t : z.G.R, |t| ≤ 1 → 0 ≤ₐ[k.g.v] (t * a + t^2/2*b).val) :
    a =ₐ[k.g.v] 0 := by
  let c := 1 + |a| + |b|
  have p : 0 < c := by unfold c; positivity
  let t := -a/c
  have s := h t (by unfold t; rw [abs_div,abs_neg,abs_of_pos p,div_le_one p]; unfold c; cash)
  have l : t * a + t^2/2*b ≤ -(a^2/c)/2 := by
    have bc : b ≤ c := by unfold c; cash
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left bc (by positivity))).trans ?_
    exact le_of_eq (by unfold t; field_simp; ring)
  xrtrop +zetaDelta only [m,s,l]

/-- Horizontal trace balance. -/
theorem balance (p : u.Paid) : u.thrust d =ₐ[k.g.v] 0 := by
  have m : k.g.Mod (∑ i, q.α i * q.ν i).val := by
    vfocus_sum; intro i; xrtrop only [q.α_ok i,q.ν_ok i]
  exact critical k _ _ (by xrtrop only [m,q.κ_ok]) (u.first_order d p)

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
