module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment

/-!
# Drifting Sky

The Peak width calculation with fluctuating, not necessarily rational,
limits of apertures. Preferred for diagonalization.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Lab

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

variable (v)
abbrev Sky := v.turret.Aperture × v.m.Q.Yaw

def horizon : v.Yaw →+ v.Sky where
  toFun b := (b.1.drift,b.2)
  map_zero' := rfl
  map_add' _ _ := rfl

def ray : ((v.F → ℝ) × v.Sky) →+ (v.m.Q.ι → ℝ) where
  toFun c := v.m.tag ((c.1, Drift.limitHom _ c.2.1),qr c.2.2)
  map_zero' := by
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero]
    exact map_zero _
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact map_add _ ((_,_),_) ((_,_),_)

lemma fee_ray (u b) :
    v.m.Q.fee (v.ray (u,b)) = v.m.Q.costs.cost (qr b.2) := rfl

lemma width_ray (u b) :
    v.m.Q.width (v.ray (u,b)) = v.m.nominal (u, Drift.limitHom _ b.1) := rfl

lemma horizon_label (x b) :
    v.ray (v.wide.here x,v.horizon b) = qr (v.head.label x b) := by
  change v.m.tag ((qr (v.F.pack x), Drift.limitHom _ b.1.drift),qr b.2) = _
  rw [Sway.limit_drift,v.m.tag_qr]; rfl


def clear (x) (b) :=
  v.F.supports x ∧ v.m.Wide (v.ray (v.wide.here x,b))

def bright (x) (b) :=
  v.F.supports x ∧ v.m.Robust (v.ray (v.wide.here x,b))

lemma horizon_clear (x b) : v.clear x (v.horizon b) ↔ v.m.zone x b := by
  rw [clear,horizon_label]
  rfl

lemma horizon_bright (x b) : v.bright x (v.horizon b) ↔ v.head.live x b := by
  rw [bright,horizon_label]
  rfl

lemma rise (u w : v.F → ℝ) (b : v.Sky) (d : u ≤ w) :
    ∃ c : Wing v.F → ℝ, 0 ≤ c ∧ v.ray (w,b) = v.ray (u,b) + v.m.Q.hor c := by
  refine ⟨v.m.nominal (w-u,0), ?_, ?_⟩
  · intro i
    rcases i with i|i
    · change 0 ≤ (w-u) i - 0 * _
      simpa using sub_nonneg.mpr (d i)
    · exact le_rfl
  · have e : v.m.Q.hor (v.m.nominal (w-u,0)) = v.ray (w-u,0) := by
      change _ = v.m.tag ((_, Drift.limitHom _ 0),qr 0)
      rw [map_zero,map_zero,v.m.tag_zero]
    rw [e,←map_add]
    simp

variable {v} {x : Qty} {b : v.Sky}

lemma clear.wide (h : v.clear x b) {u} (g : v.wide.here x ≤ u) :
    v.m.Wide (v.ray (u,b)) := by
  refine ⟨?_,h.2.2⟩
  obtain ⟨c,p,e⟩ := v.rise _ _ b g
  rw [e,map_add,v.m.Q.width_hor]
  exact h.2.1.add_nonneg p

lemma clear.pos (h : v.clear x b) : 0 < Drift.limitHom _ b.1 :=
  h.2.1.pos

lemma bright.clear (h : v.bright x b) (m : v.m.Good) : v.clear x b :=
  ⟨h.1,m.wide h.2⟩

lemma bright.robust (h : v.bright x b) (m : v.m.Good) {u} (g : v.wide.here x ≤ u) :
    v.m.Robust (v.ray (u,b)) := by
  obtain ⟨c,p,e⟩ := v.rise _ _ b g
  rw [e]
  exact h.2.add_silver (m.healthy.hor_silver p)

lemma clear.white (h : v.clear x b) (m : v.m.Good) (l : v.m.HasLanes) :
    v.F.White x := m.white l h.1 h.2.1

lemma sky_relief (d : v.m.Q.E) :
    v.ray (0,-((0,d.val) : v.Sky)) = Orchard.Prices.relief v.m.Q d := by
  have e := v.horizon_label 0 (-v.m.bill v.U d)
  rw [map_zero,map_neg] at e
  exact e.trans (congrArg qr ((v.m.accord v.U).move d))

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
