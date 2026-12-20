module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.GridCuts
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Factor

/-! Extending grid links in the second lattice argument. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

namespace Tower.Lat

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {L K A : T.Lat}

theorem peek_surj (h : K ≤ A) : Function.Surjective (peek L K L A) := by
  rw [peek_eq le_rfl h]
  exact trim_surj _ _ le_sup_left

theorem peek_inj (h : L ≤ A) : Function.Injective (peek L K A K) := by
  rw [peek_eq h le_rfl]
  exact trim_inj _ _ inf_le_right

end Tower.Lat

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem half_exists (a : ℝ) (k : G.Join K K') :
    ∃ m : P.Link ((R.down a).window K) ((R'.down a).window K'),
      ∀ᶠ b in atTop, (G.cell a b).map m (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ := by
  obtain ⟨d, hd⟩ := k.1.2
  have d' := (G.mark d).le k hd
  obtain ⟨m, hm⟩ := (G.cell a d).over_epi ((R.down a).peek (R.down d) (R.down a) K)
    _ (hd.mono fun _ e => Lat.peek_surj e) (Lat.peek_surj d') (by
      rw [Lat.peek_ker d']
      change _ = K'.rigid.cut _ _
      rw [← k.2, ← G.cell_cut]
      exact Link.cut_congr' _ (hd.mono fun _ e => Lat.peek_ker e))

  use m
  filter_upwards [eventually_ge_atTop d] with b hb
  rw [← Lat.peek_comp le_rfl (R'.down_anti hb) le_rfl d', ← hm, ← G.cell_peek le_rfl hb,
    ← Link.map_comp]
  exact Link.map_congr' _ _ (hd.mono fun i e =>
    (Lat.peek_comp le_rfl ((R i).down_anti hb) le_rfl e).symm)

def half (a : ℝ) (k : G.Join K K') :
    P.Link ((R.down a).window K) ((R'.down a).window K') :=
  (G.half_exists a k).choose

theorem half_proj (a : ℝ) (k : G.Join K K') :
    ∀ᶠ b in atTop, (G.cell a b).map (G.half a k) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (G.half_exists a k).choose_spec

theorem half_cell (a b : ℝ) : G.half a (G.mark b) = G.cell a b := by
  obtain ⟨d, h, hd⟩ := ((G.half_proj a (G.mark b)).and (eventually_ge_atTop b)).exists
  apply (G.cell a d).ext_epi (TowerFam.Lats.peek _ _ _ _)
  · rw [h]
    exact Lat.peek_surj (R'.down_anti hd)
  · rw [h, G.cell_peek le_rfl hd]

theorem half_cut (a : ℝ) (k : G.Join K K') (U : ∀ i, (X i).Rigid) :
    (G.half a k).cut (fun i => (U i).cut _ _) = (G.pass U).cut _ _ := by
  obtain ⟨b, h, hb⟩ := ((G.half_proj a k).and k.1.lower).exists
  have e := (G.mark b).le k hb
  rw [← (G.pass U).cut_right e, ← Lat.peek_eq, ← h, ← G.cell_cut, ← Link.cut_map]
  apply Link.cut_congr'
  filter_upwards [hb] with i hi
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq le_rfl hi, (U i).cut_right]

theorem half_resonant (k : G.Join K K') (l : G.Join L L') (t : ℝ)
    (h : c ≤ a+t) (p : ∀ᶠ i in s.filter, (K i).down t ≤ L i) :
    S.Resonant (G.half a k) (G.half c l) t := by
  obtain ⟨d, v, hd⟩ := ((G.half_proj c l).and l.1.lower).exists
  obtain ⟨b, u, hb, hbd⟩ := ((G.half_proj a k).and
    (k.1.lower.and (eventually_ge_atTop (d-t)))).exists
  have bd : d ≤ b+t := sub_le_iff_le_add.mp hbd
  have sq := S.square (G.cell a b) (G.cell c d) (G.half a k) (G.half c l) t
    (fun _ => Lat.peekShift t _ _ _ _) (fun _ => Lat.peekShift t _ _ _ _)
    (fun _ => Lat.semi_peekShift ..) (fun _ => Lat.semi_peekShift ..)

    (f := TowerFam.Lats.peek _ _ _ _) (g := TowerFam.Lats.peek _ _ _ _) (by
      filter_upwards [hb, hd, p] with i hi hj hp z
      exact Lat.shift_square le_rfl hi le_rfl hj t
        ((R i).down_down_le h) ((R i).down_down_le bd)
        ((R i).down_down_le h) hp z)
  rw [u, v] at sq
  intro z
  have hi := (G.mark b).le k hb
  obtain ⟨w, rfl⟩ := Lat.peek_surj hi z
  rw [sq, G.resonant t h bd]
  exact (Lat.shift_square le_rfl hi le_rfl ((G.mark d).le l hd) t
    (R'.down_down_le h) (R'.down_down_le bd)
    (R'.down_down_le h) ((k.down t).le l p) w).symm

theorem half_peek (k : G.Join K K') (l : G.Join L L')
    (h : c ≤ a) (p : ∀ᶠ i in s.filter, K i ≤ L i) :
    (G.half a k).map (G.half c l) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (resonant_zero_iff (.of_forall fun i => (R i).down_anti h) p
    (R'.down_anti h) (k.le l p)).mp
      (G.half_resonant k l 0 (by simpa) (by simpa))

end StagePortal.Swing.Grid
end OAI.NumberTheory.ShaFiniteness
