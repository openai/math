module

public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.AR.TraceRow
public import OAI.NumberTheory.Langlands.Prism.PrismLinks
import OAI.NumberTheory.Langlands.LimitBasic

/-!
# Trace in rooms

A trace row with compatible clocks yields a BTLimit, compatible
with prisms.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

/-- Replace all lattices by isomorphic versions, consistently scaling rank. -/
def RankLimit.repack {I : Type} {L L' : I → Type} {M M' : Type}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
    [∀ i, Lattice (L' i)] [∀ i, BoundedOrder (L' i)] [∀ i, Ranked (L' i)]
    [Lattice M] [BoundedOrder M] [Ranked M]
    [Lattice M'] [BoundedOrder M'] [Ranked M']
    {U : UFrame I} {k : I → ℝ}
    (t : RankLimit U L k M) (e : ∀ i, L' i ≃o L i) (f : M ≃o M')
    (c : ℝ) (hc : c ≠ 0) (he : ∀ i x, rk (e i x) = c * rk x)
    (hf : ∀ x, c * rk (f x) = rk x) :
    RankLimit U L' k M' where
  toFun x := f (t (fun i => e i (x i)))
  map_sup' x y := by rw [← map_sup, ← map_sup]; simp only [Pi.sup_def, map_sup]
  map_inf' x y := by rw [← map_inf, ← map_inf]; simp only [Pi.inf_def, map_inf]
  map_top' := by simp; exact map_top t
  map_bot' := by simp; exact map_bot t
  nonneg := t.nonneg
  tendsto_rk' x := by
    have h := (t.tendsto_rk (fun i => e i (x i))).div_const c
    rw [← hf, mul_div_cancel_left₀ _ hc] at h
    simpa only [he, mul_div_assoc, mul_div_cancel_left₀ _ hc] using h

namespace AR.TraceRow

variable {I J : Type} {n : I → ℝ} {R : J → AR n} {S : AR n}
    {X : ∀ j, (R j).C} {Y : S.C} {U : UFrame J} {k : J → ℝ}
    {t : TraceRow U k R X S Y}
    {c : ∀ j, (R j).Stationary} {d : S.Stationary}
    (h : t.Clocks c d) {v : I}
    (P : ∀ j, (R j).Room (c j) v (X j)) (Q : S.Room d v Y)

def Clocks.btLimit : BTLimit U (fun j => (0 : P j)) k (0 : Q) where
  win w := (t.win v 0 w).repack (fun j => ((P j).win w).symm) (Q.win w)
    w w.property.ne' (fun j => (P j).len_win_symm w) (Q.len_win w)
  layer_win {w a u} fit x := by
    change BTWin.layer _ _ (Q.win w (t.win _ _ _ _)) = Q.win u (t.win _ _ _ _)
    have hl : 0 ≤ 0+a := by simpa using fit.nonneg
    have hr : u.val+a ≤ w := by rw [add_comm]; exact fit.end_le
    rw [Q.layer_win_eq_iff fit, ← h v a, ← t.win_pull _ le_rfl hr,
      ← t.win_push _ hl le_rfl]
    refine congrArg _ (funext fun j => ?_)
    exact ((P j).layer_win_eq_iff fit ..).mp (by simp)

lemma Clocks.btLimit_win (w : PosReal) (u : ∀ j, Sb ((R j).win v (X j) 0 w)) :
    (h.btLimit P Q).win w (fun j => (P j).win w (u j)) =
      Q.win w (t.win v 0 w u) := by
  change Q.win w (t.win v 0 w _) = _
  simp

lemma Clocks.limits : Prism.Limits (fun j => (P j).prism) Q.prism t.gen (h.btLimit P Q) := by
  intro w u
  rw [Room.prism_rect, ← t.sp, ← h.btLimit_win P]
  rfl

lemma Clocks.btLimit_lift {b : ℝ} (hb : 0 < b)
    (u : ∀ j, Sb ((R j).win v (X j) 0 b)) :
    (h.btLimit P Q).lim (fun j => (P j).lift (u j)) = Q.lift (t.win v 0 b u) := by
  let w : PosReal := ⟨b,hb⟩
  have he := (h.btLimit P Q).lim_make ⟨0,w⟩ (fun j => (P j).win w (u j))
  rw [h.btLimit_win] at he
  simpa only [BT.Frame.make, shift_zero, Win.Room.val_win] using he

end AR.TraceRow
end OAI.NumberTheory.Langlands
