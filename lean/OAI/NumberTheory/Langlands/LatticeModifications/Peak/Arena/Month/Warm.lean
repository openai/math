module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wicks
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded

/-!
# Peak Axis: annual earnings at fixed refinement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge


namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}


variable {u : v.Pick} {m : Month P u}

def Month.Prize (m : Month P u) (d : Dawn v) {Y} (x : Button v.machine Y) :=
  m.q.Voucher x m.O.native d.aperture
    (m.q.shape (v.wide.here d.w, d.aperture)) (m.fee d.f)

namespace Month.Valid
variable (h : m.Valid)
include h

lemma spans (j l) : m.q.Spans j l := by
  intro i hi hj k hk
  rw [h.active] at hi
  rw [h.active,map_add,map_nsmul,nsmul_eq_mul] at hj ⊢
  rcases le_total 0 (Drift.limitHom _ j) with p|p
  · exact add_pos_of_pos_of_nonneg hi (mul_nonneg (Nat.cast_nonneg _) p)
  · exact hj.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by exact_mod_cast hk) p))

variable {W : v.Years → Tokens} {s : Stock v} {k : ℕ}

lemma braid (b : v.head.Valid v.F) (d : Dawn v) {Y l} {x : Button v.machine Y}
    (wt : Annual.Twist v.wide (d.permit s W k u) l x) :
    m.q.Braided (d.permit s W k u) (d.unit k).w (d.unit k).aperture l x where
  twist := wt
  nonneg := (b.bright ((d.unit k).live b)).1.nonneg
  spans := h.spans _ _
  steps := fun _ _ hx => ⟨(Approaches.const (d.unit k).support).congr
    (hx.mono fun _ hy => hy.2.1.width.symm), hx.mono fun _ hy => hy.2.1.plain⟩

variable [WageKit]

lemma award (b : v.head.Valid v.F) (d : Dawn v) (w : Reserve v.st W) (e : m.Earn s)
    {Y} {x : Button v.machine Y} {t : ℚ} (tp : 0 < t)
    (align : (count k t : ℚ) * mesh k = t)
    (wt : Annual.Twist v.wide (d.permit s W k u) (count k t) x) :
    m.Prize (d.scale t tp) x := by
  have bits : Annual.Bits v.wide (d.permit s W k u) Y
      (fun _ z => m.Prize (d.unit k) z) := by
    intro Z z hz
    refine e (d.unit k) Z z ?_ ?_
    · exact Turret.buffered_out (w.mono (hz.mono fun _ hy => hy.2.1.inside)).spare.roleSpare
    · filter_upwards [hz] with y hy
      have c := hy.2.1
      exact ⟨⟨c.legal,c.fits,c.plain,c.batch rfl,c.width⟩,hy.2.2.2⟩
  have tw := (WageKit.ledger h.ready).twines (v.mild) (h.braid b d wt)
  have win := tw.voucher m.O.native h.ready.sound _ _ bits
  obtain ⟨w',j',f'⟩ := d.scale_coords k tp align
  have ap : (d.scale t tp).aperture = count k t • (d.unit k).aperture := by
    simp only [Dawn.aperture, j', map_nsmul]
    rfl
  rw [← map_nsmul, Prod.smul_mk, ← map_nsmul, ← map_nsmul, ← f', ← w', ← ap] at win
  exact win

end Month.Valid
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
