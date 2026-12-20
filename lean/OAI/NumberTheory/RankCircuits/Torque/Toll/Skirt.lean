/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Basis
public import OAI.NumberTheory.RankCircuits.Square.STA.Restrict
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Cold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

namespace SQ.Fixture

lemma thin_self (s : Slot) {r} (hr : Stairs.StairFrac r) :
    (s.thin r).self ≤ s.self := by
  have e : (s.thin r).self = r^2*s.self := by
    simp only [Slot.self, Slot.ell, s.thin_I, s.thin_t hr, s.thin_nu hr]
    ring
  rw [e]
  exact mul_le_of_le_one_left s.self_pos.le (pow_le_one₀ hr.1.le hr.2.le)

variable {z : Station} (k : Fixture z)
variable {s : Slot}

lemma suffixX_lower (hs : s.Mod z.u) {r} (hr : Stairs.StairFrac r) :
    -(3*k.tax s) ≤ₐ[z.u.v] (k.bank s).d (z.suffixX s r) := by
  let t := s.thin r
  have le : t ≤ s := s.thin_le _
  have ht : t.Mod z.u := by
    simp only [t, Slot.Mod, Slot.a, s.thin_I, s.thin_t hr]
    trop
  have price : (k.bank s).Budget z.u (k.bank t) (z.res s t) (z.tax t) :=
    z.slot_res (by trop) le (by trop) k.worn_base
  have g := price.grade ⊤ ⊥
  simp [Hom.pass, Hom.stop] at g
  unfold Station.suffixX
  xrtrop only [g, k.bank_covers t, thin_self s hr, k.vol_lower hs,
    k.d_upper ht (z.res s t).range] unfold [t]

lemma rampX_lower (hs : s.Mod z.u) :
    -(7*k.tax s) ≤ₐ[z.u.v] (k.bank s).dg (z.rampX s) := by
  apply k.bank_window hs ((z.rampX_box s).mono (by norm_num))
  refine (z.rampX_follows (by trop : z.Live s)).all
    (fun U => -(3*k.tax s) ≤ₐ[z.u.v] (k.bank s).d U)
      ?_ ?_ (fun _ => k.suffixX_lower hs)
  · rw [d_top]
    trop [k.vol_lower hs]
  · rw [d_bot]
    rtrop

end SQ.Fixture
end OAI.NumberTheory.RankCircuits
