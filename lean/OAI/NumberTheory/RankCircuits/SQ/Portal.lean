/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Tally.X

public import OAI.NumberTheory.RankCircuits.SQ.CorrectionSetup
public import OAI.NumberTheory.RankCircuits.Rectangle.API

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)

abbrev Rix := k.corr.Idx

@[internal] def prime (i : k.Rix) := k.corr.prime i

theorem distant (i : k.Rix) : k.Remote (k.prime i) := k.remote_prime i

theorem has (i : k.Rix) : z.Has (k.prime i) := (k.distant i).has

@[trop_trigger HPrime.log] theorem bounds_log (i : k.Rix) :
    k.g.Mod (k.prime i).log := by
  trop [(k.distant i).log]

@[trop_trigger HPrime.num] theorem bounds_prime (i : k.Rix) :
    k.R.v ≤ (k.prime i).num ^ 2 ∧ (k.prime i).num ≤ k.R.v ^ 2 := k.distant i

theorem mod_B_nu : k.R.Mod k.B.nu := by trop [k.good_B]

@[internal] def footprint (i : k.Rix) := k.B.I.scale (k.prime i).num⁻¹

theorem fp_a (i : k.Rix) : (k.footprint i).a = (k.prime i).num⁻¹ * k.B.a := by
  have h := inv_pos.mpr (k.prime i).num_pos
  standardize with h; exact Band.a_scale _ h

theorem fp_b (i : k.Rix) : (k.footprint i).b = (k.prime i).num⁻¹ * k.B.b := by
  have h := inv_pos.mpr (k.prime i).num_pos
  standardize with h; exact Band.b_scale _ h

@[internal] def Hit (s : Slot) (i : k.Rix) : Prop := k.footprint i ⊆ s.I

@[internal] def thick (s : Slot) (i : k.Rix) : ℝˢ :=
  if k.Hit s i then min s.t k.T.v else (z.n : ℝˢ)⁻¹

theorem thick_bounds (s : Slot) (i : k.Rix) : 0 < k.thick s i ∧ k.thick s i ≤ k.T.v := by
  unfold thick; split <;> trop

/-- Paired slot for remote observations. If footprint not contained,
we nevertheless use lens syntax but force dimension zero via negligible thickness.
Large thickness cap serves only to give legal constructions on the whole domain. -/
@[internal] def low (s : Slot) (i : k.Rix) : Slot :=
  Slot.mk (k.footprint i) (k.thick s i) (k.thick_bounds s i).1 (by
    rw [fp_b, fp_a, mul_left_comm 2]
    gcongr
    · exact (inv_pos.mpr (k.prime i).num_pos).le
    · exact Slot.b_le _)

theorem low_I (s : Slot) (i : k.Rix) : (k.low s i).I = k.footprint i := Slot.I_mk ..

theorem low_t (s : Slot) (i : k.Rix) : (k.low s i).t = k.thick s i := Slot.t_mk ..

@[trop_trigger Slot.t] theorem low_bound (s : Slot) (i : k.Rix) : (k.low s i).t ≤ k.T.v := by
  rw [low_t]; exact (k.thick_bounds s i).2

theorem pairing (s : Slot) (i : k.Rix) : z.Pairing (k.low s i) k.B (k.prime i) 1 := by
  have fa : (k.low s i).a = _ := (congrArg HB.a (k.low_I s i)).trans (k.fp_a i)
  have e (x : ℝˢ) : x = (k.prime i).num ^ (1:ℕˢ) * ((k.prime i).num⁻¹ * x) := by
    have h := (k.prime i).num_pos
    standardize with h
    rw [pow_one,mul_inv_cancel_left₀ h.ne']
  refine ⟨?_,k.live_B,k.has i,by standardize; decide,?_,?_⟩
  · trop
  · rw [fa]; exact e _
  · unfold Slot.b; rw [low_I, fp_b]; exact e _

theorem Hit.low_le {k : Setup z} {s i} (h : k.Hit s i) : k.low s i ≤ s := by
  rw [Slot.le_def, low_I, low_t, thick, ite_eq_left h]
  exact ⟨h,min_le_left ..⟩

section


def node (s : Slot) (i : k.Rix) := z.Lens (k.low s i) k.B (k.prime i)

@[legal] theorem legal_node : Legal k.node := by unfold node; legal

def lo (s : Slot) (i : k.Rix) : z.Y s (k.prime i) .canon ⟶ₕ k.node s i :=
  z.loOn (k.low s i) k.B s (k.prime i)
def hi (s : Slot) (i : k.Rix) : z.Y k.B (k.prime i) .canon ⟶ₕ k.node s i :=
  z.hi (k.low s i) k.B (k.prime i)

@[legal] theorem legal_lo : Legal k.lo := by unfold lo; legal
@[legal] theorem legal_hi : Legal k.hi := by unfold hi; legal


theorem node_dim (s : Slot) (i : k.Rix) :
    (k.node s i).dim = z.G.res ((k.low s i).t * k.B.nu * (k.prime i).log) :=
  z.dim_Lens (k.pairing s i)

theorem mod_node_dim (s : Slot) (i : k.Rix) : z.u.Mod (k.node s i).dim := by
  rw [node_dim]
  let ν := k.B.nu
  change z.u.Mod (z.G.res ((k.low s i).t * ν * (k.prime i).log))
  rtrop only [show k.R.Mod ν from k.mod_B_nu]

def port (s : Slot) : k.corr.Port z.H where
  atPrime := k.node s
  legal₀ := by legal
  mod_at i := by
    change z.r.Mod _
    xrtrop only [k.mod_node_dim s i]

@[legal] theorem legal_port : Legal k.port := by unfold port; legal

variable {s : Slot}

theorem miss_dim {i : k.Rix} (h : ¬ k.Hit s i) : (k.node s i).dim = 0 := by
  rw [node_dim, low_t, thick, ite_eq_right h]
  let ν := k.B.nu
  change z.G.res ((z.n:ℝˢ)⁻¹ * ν * (k.prime i).log) = 0
  rtrop only [show k.R.Mod ν from k.mod_B_nu]

theorem miss_eq {i : k.Rix} (h : ¬ k.Hit s i)
    {o : Obs z.G} (x y : (k.node s i).El o) : x = y := by
  have e : (⊤ : (k.node s i).Sub) = ⊥ := by
    rw [← Sub.dim_eq_zero, Sub.dim_top, k.miss_dim h]
  rw [← sub_eq_zero]
  exact Sub.mem_bot.mp (by rw [← e]; exact Sub.mem_top)

theorem lo_surj (hs : z.Live s) (i : k.Rix) : (k.lo s i).Surjective := by
  by_cases h : k.Hit s i
  · exact z.loOn_surj (k.pairing s i) hs h.low_le
  · exact fun _ _ => ⟨0,k.miss_eq h _ _⟩

theorem hi_surj (s : Slot) (i : k.Rix) : (k.hi s i).Surjective :=
  z.hi_surj (k.pairing s i)

theorem lo_ey (hs : z.Live s) {x} (hw : z.Width x) (i : k.Rix) :
    (k.lo s i).comp (z.ey s (k.prime i) x) =
      (k.hi s i).comp (z.ey k.B (k.prime i) x) := by
  by_cases h : k.Hit s i
  · exact (z.loOn_ey (k.pairing s i) hs h.low_le hw).trans (z.lo_ey (k.pairing s i) hw)
  · exact Hom.ext fun _ => k.miss_eq h _ _

end

end OAI.NumberTheory.RankCircuits.SQ.Setup
