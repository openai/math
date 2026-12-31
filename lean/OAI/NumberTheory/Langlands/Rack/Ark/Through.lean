module

public import OAI.NumberTheory.Langlands.Rack.Ark.ArkThrough
public import OAI.NumberTheory.Langlands.Win.Room.RoomFlow

/-!
# Ark dry estimate in raw windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack.Ark

variable {X Y Z : Type*}
  [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]
  [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]
  {o : Y} {p : Z} {B : Shares} {η : ℝ} {w v : PosReal}

def vend (d : BT.Dimmer o p) (w : PosReal) (x : Y) : BTWin o w :=
  d.emb w (BTWin.clip p w (d.restrict x))

variable [Lattice X] [Ranked X] [BT X] [RankCC X]

private theorem gap_aux {j : Y → X} (hj : LeftEmb j)
    (T : Ark X B η) (h : (v : ℝ) = η * w) (d : BT.Dimmer o p)
    {q : X} (hq : j o = q)
    (x : B → Y) (y : Y) (hy : T.map (fun i => j (x i)) q = j y)
    (u : B → BTWin q w) (z : BTWin q v)
    (hu : ∀ i, (u i).val.val = j (vend d w (x i)).val.val)
    (hz : z.val.val = j (vend d v y).val.val) :
    gap ((T.flow q h).map (B.vec u)) z ≤ B.avg (fun i => gap p (d.restrict (x i))) / w := by
  subst q
  rw [show u = (fun i => hj.dplug d w (x i)) from funext fun i => BTWin.ext (hu i),
    show z = hj.dplug d v y from BTWin.ext hz]
  exact T.gap_dplug hj d h x y hy

variable {C : Ac.{0}} [Abel C] [Measured C]
    {W : Win C} {c : Win.Clock W} {r : ℝ} {Q : Win.Room c r}

theorem gap_raw {j : Y → Q} (hj : LeftEmb j) (h0 : j o = 0)
    (T : Ark Q B η) (h : (v : ℝ) = η * w) (d : BT.Dimmer o p)
    (x : B → Y) (y : Y) (hy : T.map (fun i => j (x i)) 0 = j y)
    (u : B → Win.Raw W w) (z : Win.Raw W v)
    (hu : ∀ i, Q.lift (u i) = j (vend d w (x i)).val.val)
    (hz : Q.lift z = j (vend d v y).val.val) :
    gap ((Q.flow (T.flow 0 h)).map u) z ≤ v / w * B.avg (fun i => gap p (d.restrict (x i))) := by
  rw [← Q.gap_win, Q.win_flow, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (gap_aux hj T h d h0 x y hy _ _ hu hz) v.property.le

section

variable {X₁ X₂ : Type*}
    [Lattice X₁] [Ranked X₁] [BT X₁] [Lattice X₂] [Ranked X₂] [BT X₂]
    (T : Ark X₁ B η) (j : X₁ ≃o X₂)
    (hs : ∀ x t, j (shift x t) = shift (j x) t) (hr : ∀ x, rk (j x) = rk x)

def send : Ark X₂ B η where
  total := T.total
  pos := T.pos
  le := T.le
  map x y := j (T.map (fun i => j.symm (x i)) (j.symm y))
  gap_le x z y t := by
    have h a b : gap (j a) (j b) = gap a b := by rw [gap, gap, ← OrderIso.map_inf, hr, hr]
    have h' a b : gap (j.symm a) (j.symm b) = gap a b := by rw [← h]; simp
    rw [h]
    exact (T.gap_le ..).trans_eq (by simp only [h'])
  rank x y := by
    have h' a : rk (j.symm a) = rk a := by rw [← hr]; simp
    rw [hr, T.rank]; simp only [h']
  shifts x y a b := by
    have h u t : j.symm (shift u t) = shift (j.symm u) t := by
      apply j.injective; rw [hs]; simp
    simp only [h, T.shifts, hs]
  const u := by simp [T.const]

theorem send_map (x y) :
    (T.send j hs hr).map (fun i => j (x i)) (j y) = j (T.map x y) := by
  simp [send]

end
end OAI.NumberTheory.Langlands.Rack.Ark
