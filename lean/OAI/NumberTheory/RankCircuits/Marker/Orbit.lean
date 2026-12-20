module
public import OAI.NumberTheory.RankCircuits.Marker.Amplify
public import OAI.NumberTheory.RankCircuits.Marker.Follow
public import OAI.NumberTheory.RankCircuits.Marker.SyncMetric
public import OAI.NumberTheory.RankCircuits.Igneous.Giant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Sync

open Arena NSA Growth ScaleSeq

variable {A : Arena topS}

abbrev Play (V : A.Obj) := Move →* V.Aut

variable {V : A.Obj}

/-- Rotation-stability around the live marker pool. -/
structure Steady (P : Play V) (k : ℕˢ) (X : V.Pt) : Prop where
  mod : gS.Mod (len X 0)
  turn {s : Move} {u : HGL Marker ℝ} :
    Realizes s (wide u) → Turn u → FixedOff (pool k) u → gS.Tiny (len X (P s X))

/-- Canonical move for a score parameter. -/
@[internal] def strike (x : ScoreVec) : Move := follow (dil x)

theorem strike_realizes {k : ℕˢ} {a} {x : ScoreVec} (h : ScoreOK k a x) :
    Realizes (strike x) (wide (dil x)) :=
  realizes_follow (by rw [h.dil_det,abs_one]) h.dil_mild

/-- Cross square. -/
def lap (P : Play V) (X Y : V.Pt) (x : ScoreVec) : ℝˢ :=
  dsq X (P (strike x) Y)

namespace Steady

variable {P : Play V} {k : ℕˢ} {X Y : V.Pt}

theorem half (hx : Steady P k X) (hy : Steady P k Y) : Steady P k (Sync.half X Y) where
  mod := by trop only [len_half X Y 0,hx.mod,hy.mod]
  turn {s u} r t o := by trop only [len_disp_half X Y (P s),hx.turn r t o,hy.turn r t o]

theorem dist_mod (hx : Steady P k X) (hy : Steady P k Y) (r : V.Aut) :
    gS.Mod (len X (r Y)) := by
  have t := len_tri X 0 (r Y)
  have e : len 0 (r Y) = len Y 0 := by rw [len_symm,← len_aut Y 0 r,r.embeds.zero]
  trop only [hx.mod,hy.mod,t,e]

theorem orbit (hx : Steady P k X) {s t : Move} {g : HGL Col ℝ}
    (hs : Realizes s g) (ht : Realizes t g) : gS.Tiny (len (P s X) (P t X)) := by
  have r := hs.inv.mul ht
  rw [inv_mul_cancel,← wide_one] at r
  have h := hx.turn r turn_one (fixedOff_one _)
  rw [← len_aut _ _ (P s),map_mul,map_inv,
    Obj.Iso.mul_apply,Obj.Iso.apply_inv_apply] at h
  exact h

variable {x y : ScoreVec} {a : ℝˢ}

theorem lap_of (hx : Steady P k X) (hy : Steady P k Y) (h : ScoreOK k a x)
    {s : Move} (hs : Realizes s (wide (dil x))) :
    lap P X Y x =ₐ[gS.v] dsq X (P s Y) :=
  dsq_close (by rw [len_self]; trop) (hy.orbit (strike_realizes h) hs) (hx.dist_mod hy _)

theorem lap_zero (hx : Steady P k X) (hy : Steady P k Y) :
    lap P X Y 0 =ₐ[gS.v] dsq X Y := by
  simpa using hx.lap_of hy (score_zero k (le_refl 0)) (s := 1)
    (by simpa using Realizes.one)

theorem lap_neg (hx : Steady P k X) (hy : Steady P k Y) (h : ScoreOK k a x) :
    lap P X Y (-x) =ₐ[gS.v] lap P Y X x := by
  have r := (strike_realizes h).inv
  rw [← wide_inv, ← dil_neg] at r
  have z := hx.lap_of hy h.neg r
  rw [← dsq_aut _ _ (P (strike x)),map_inv,Obj.Iso.apply_inv_apply,dsq_symm] at z
  exact z

theorem lap_perm (hx : Steady P k X) (hy : Steady P k Y) (r : HPerm Marker)
    (off : ∀ i, i ∉ pool k → r i = i) (h : ScoreOK k a x) :
    lap P X Y (reshuffle r x) =ₐ[gS.v] lap P X Y x := by
  let s := follow (reorder r)
  let t := strike (reshuffle r x)
  have turn := reorder_turn r
  have fixed := reorder_off _ _ off
  have rs : Realizes s (wide (reorder r)) :=
    realizes_follow turn.det (turn.mild (by trop))
  have rt : Realizes t (wide (dil (reshuffle r x))) :=
    strike_realizes (h.reshuffle r off)
  have rr : Realizes (s⁻¹ * (t*s)) (wide (dil x)) := by
    have z := rs.inv.mul (rt.mul rs)
    rw [← wide_mul, reshuffle_eq, ← reorder_dil, wide_mul,inv_mul_cancel_left] at z
    exact z
  have eq := hx.lap_of hy h rr
  rw [← dsq_aut _ _ (P s),map_mul,map_mul,map_inv,Obj.Iso.mul_apply,Obj.Iso.mul_apply,
    Obj.Iso.apply_inv_apply] at eq
  have compare : dsq X (P t Y) =ₐ[gS.v] dsq (P s X) (P t (P s Y)) :=
    dsq_close (hx.turn rs turn fixed) (by rw [len_aut]; exact hy.turn rs turn fixed)
      (hx.dist_mod hy _)
  change dsq X (P t Y) =ₐ[gS.v] _
  trop only [eq,compare]

theorem lap_two (hx : Steady P k X) (hy : Steady P k Y) {z : ScoreVec}
    (h : ScoreOK k a x) (i : ScoreOK k a y) (j : ScoreOK k a z) (e : x + y = z) :
    lap P X Y y =ₐ[gS.v] dsq (P (strike x) X) (P (strike z) Y) := by
  have r := (strike_realizes h).inv.mul (strike_realizes j)
  conv at r => arg 2; rw [← e,dil_add,wide_mul,inv_mul_cancel_left]
  have c := hx.lap_of hy i r
  rw [← dsq_aut _ _ (P (strike x)),map_mul,map_inv,Obj.Iso.mul_apply,
    Obj.Iso.apply_inv_apply] at c
  exact c

theorem lap_quad (hx : Steady P k X) (hy : Steady P k Y)
    (h : ScoreOK k a x) (i : ScoreOK k a y) (d : Apart x y)
    (small : voice x + voice y ≤ a) :
    lap P X Y (x+y) + lap P X Y (x-y) ≤ₐ[gS.v]
      2*lap P X Y x + lap P X X y + lap P Y Y y := by
  have plus := h.add i d small
  have q := dsq_quad X (P (strike y) X) (P (strike x) Y) (P (strike (x+y)) Y)
  have p := hx.lap_two hy i (h.sub i d small) h (by abel)
  have b := hx.lap_two hy i h plus (add_comm ..)
  have c := hy.lap_two hy h i plus rfl
  unfold lap at *
  trop only [q,p,b,c]

end Steady
end OAI.NumberTheory.RankCircuits.Igneous.Sync
