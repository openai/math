module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.GridHalf

/-! Extending grid links in the first lattice argument. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem full_exists (l : G.Join L L') (k : G.Join K K') :
    ∃ m : P.Link (L.window K) (L'.window K'),
      ∀ᶠ a in atBot, m.map (G.half a k) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ := by
  obtain ⟨d, hd⟩ := l.1.1
  have d' := l.le (G.mark d) hd
  obtain ⟨m, hm⟩ := (G.half d k).over_mono (L.peek K (R.down d) K) _
    (hd.mono fun _ e => Lat.peek_inj e) (Lat.peek_inj d') (by
      rw [Lat.peek_range d']
      change _ = L'.rigid.cut _ _
      rw [← l.2, ← G.half_cut]
      exact Link.cut_congr' _ (hd.mono fun _ e => Lat.peek_range e))
  use m
  filter_upwards [eventually_le_atBot d] with a ha
  rw [← Lat.peek_comp d' le_rfl (R'.down_anti ha) le_rfl, ← hm,
      ← G.half_peek k k ha (.of_forall fun _ => le_rfl), ← Link.map_comp]
  exact Link.map_congr' _ _ (hd.mono fun i e =>
    (Lat.peek_comp e le_rfl ((R i).down_anti ha) le_rfl).symm)

def full (l : G.Join L L') (k : G.Join K K') :
    P.Link (L.window K) (L'.window K') :=
  (G.full_exists l k).choose

theorem full_incl (l : G.Join L L') (k : G.Join K K') :
    ∀ᶠ a in atBot, (G.full l k).map (G.half a k) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (G.full_exists l k).choose_spec

theorem full_half (a : ℝ) (k : G.Join K K') :
    G.full (G.mark a) k = G.half a k := by
  obtain ⟨c, h, hc⟩ := ((G.full_incl (G.mark a) k).and (eventually_le_atBot a)).exists
  symm
  apply (G.half c k).ext_mono (TowerFam.Lats.peek _ _ _ _)
  · rw [h]
    exact Lat.peek_inj (R'.down_anti hc)
  · rw [h, G.half_peek k k hc (.of_forall fun _ => le_rfl)]

theorem full_resonant (l : G.Join L L') (k : G.Join K K')
    (p : G.Join A A') (q : G.Join B B') (t : ℝ)
    (u : ∀ᶠ i in s.filter, (L i).down t ≤ A i)
    (v : ∀ᶠ i in s.filter, (K i).down t ≤ B i) :
    S.Resonant (G.full l k) (G.full p q) t := by
  obtain ⟨a, ea, ha⟩ := ((G.full_incl l k).and l.1.upper).exists
  obtain ⟨c, ec, hc, h⟩ := ((G.full_incl p q).and
    (p.1.upper.and (eventually_le_atBot (a+t)))).exists
  have sq := S.square (G.full l k) (G.full p q) (G.half a k) (G.half c q) t
    (fun _ => Lat.peekShift t _ _ _ _) (fun _ => Lat.peekShift t _ _ _ _)
    (fun _ => Lat.semi_peekShift ..) (fun _ => Lat.semi_peekShift ..)
    (f := TowerFam.Lats.peek _ _ _ _) (g := TowerFam.Lats.peek _ _ _ _) (by
      filter_upwards [ha, hc, u, v] with i hi hj hu hv z
      exact Lat.shift_square hi le_rfl hj le_rfl t hu hv ((R i).down_down_le h) hv z)

  rw [ea, ec] at sq
  intro z
  have j := p.le (G.mark c) hc
  have w := (k.down t).le q v
  apply Lat.peek_inj j
  rw [← sq, G.half_resonant k q t h v]
  exact Lat.shift_square (l.le (G.mark a) ha) le_rfl j le_rfl t
    ((l.down t).le p u) w (R'.down_down_le h) w z

theorem full_peek (l : G.Join L L') (k : G.Join K K')
    (p : G.Join A A') (q : G.Join B B')
    (u : ∀ᶠ i in s.filter, L i ≤ A i) (v : ∀ᶠ i in s.filter, K i ≤ B i) :
    (G.full l k).map (G.full p q) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (resonant_zero_iff u v (l.le p u) (k.le q v)).mp
    (G.full_resonant l k p q 0 (by simpa) (by simpa))

private theorem full_cut_of_le (l : G.Join L L') (k : G.Join K K')
    (h : ∀ᶠ i in s.filter, K i ≤ L i)
    (U : ∀ i, (X i).Rigid) :
    (G.full l k).cut (fun i => (U i).cut _ _) = (G.pass U).cut _ _ := by
  obtain ⟨a, e, ha⟩ := ((G.full_incl l k).and l.1.upper).exists
  rw [← (G.pass U).cut_left (k.le l h) (l.le (G.mark a) ha), ← Lat.peek_eq,
      ← e, ← G.half_cut a k, ← Link.cut_comap]
  apply Link.cut_congr'
  filter_upwards [h, ha] with i hi hj
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq hj le_rfl, (U i).cut_left hi]

theorem full_cut (l : G.Join L L') (k : G.Join K K') (U : ∀ i, (X i).Rigid) :
    (G.full l k).cut (fun i => (U i).cut _ _) = (G.pass U).cut _ _ := by
  obtain ⟨b, h, v⟩ := (l.1.lower.and k.1.lower).exists
  rw [← (G.pass U).cut_right ((G.mark b).le k v), ← Lat.peek_eq,
      ← G.full_peek l (G.mark b) l k (.of_forall fun _ => le_rfl) v,
      ← G.full_cut_of_le l (G.mark b) h, ← Link.cut_map]
  apply Link.cut_congr'
  filter_upwards [v] with i hi
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq le_rfl hi, (U i).cut_right]

def link : S.TLink X x where
  root := R
  Join := G.Join
  domain := G.domain
  mono := Join.le
  slide := Join.down
  sub := G.sub
  window := G.full
  window_cut_lat {_ _ _ _ A _} l k h := by
    have e := G.full_cut l k (fun i => (A i).rigid)
    rw [h.2] at e
    exact e
  window_cut_sub l k U := G.full_cut l k (fun i => (U i).rigid)
  resonant := G.full_resonant

end StagePortal.Swing.Grid
end OAI.NumberTheory.ShaFiniteness
