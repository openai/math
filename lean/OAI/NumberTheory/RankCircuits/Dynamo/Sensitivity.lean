/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

structure ClockClose (δ : ℝˢ) (f g : Fuel) : Prop where
  lo : 1 / Q 300000 ≤ δ
  hi : δ ≤ 1
  cooler : Cooler (-δ) f g
  rev : Cooler (-δ) g f

namespace ClockClose
variable {δ : ℝˢ} {f g : Fuel}

theorem symm (h : ClockClose δ f g) : ClockClose δ g f :=
  ⟨h.lo,h.hi,h.rev,h.cooler⟩

theorem shift (h : ClockClose δ f g) (s) : ClockClose δ (f.shift s) (g.shift s) :=
  ⟨h.lo,h.hi,h.cooler.shift s,h.rev.shift s⟩

theorem one (r) {u v} (d : |u-v| ≤ δ) (hi : δ ≤ 1) (lo : (1 / Q 300000) ≤ δ := by trop) :
    ClockClose δ (.one r u) (.one r v) :=
  ⟨lo,hi,.one (by cash),.one (by cash)⟩

theorem pair (r s) {u v x y} (d : |u-v| ≤ δ) (b : |x-y| ≤ δ) (hi : δ ≤ 1) (lo : (1 / Q 300000) ≤ δ := by trop) :
    ClockClose δ (.pair r u s x) (.pair r v s y) :=
  ⟨lo,hi,.pair (by cash) (by cash),.pair (by cash) (by cash)⟩

theorem nonneg (h : ClockClose δ f g) : 0 ≤ ρ δ := by rtrop [h.lo,h.hi]

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}


theorem fire (h : ClockClose δ f g) (D : Instrument E V) (b : f.OK) (X) (tim : ∀ r t, g.Has r t → D.Timed r t X) :
    D.fire f X ≤ (1 + 2*ρ δ) * D.fire g X + ρ (1 / Q 600000) := by
  rw [D.fire_apply,D.fire_apply,h.cooler.pen D]
  cash [h.rev.rate D (by trop [h.lo,h.hi]) b X tim,h.nonneg,cold_short (by trop [h.lo]) h.hi]

end ClockClose
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

namespace Session
variable {D} {S X : V.Pt} {e : Template} {r : ℝˢ} {f : Fuel} {v : Site}
variable (h : D.Session S e r f X)
include h
variable {δ : ℝˢ} {g : Fuel}

theorem cost_clock (k : D.Session S e r g X) (c : ClockClose δ f g)
    (t : e.On v) :
    D.cost (e.tag r f v) (D.run e r g X v) ≤
      (1 + 2*ρ δ) * D.cost (e.tag r g v) (D.run e r g X v)
        + ρ δ * ρ (1/W^110) := by
  by_cases m : e.mode v = .mix
  · simp [Template.tag,m]
    rtrop [c.nonneg]
  rw [h.good.cost D h.damp t,h.good.cost D h.damp t]
  obtain ⟨_,w⟩ := k.burn t m
  have q := (c.shift _).fire D (h.fuel_ok t) (D.run e r g X v)
    (fun _ _ b => k.physics.timed w (by simpa))
  refine (mul_le_mul_of_nonneg_left q (by rtrop [e.scale_bounds r v])).trans ?_
  rw [mul_add,mul_left_comm]
  refine add_le_add le_rfl ?_
  rtrop [c.lo,c.hi,e.scale_bounds r v]

theorem need_clock (k : D.Session S e r g X) (c : ClockClose δ f g)
    (t : e.On v) :
    e.need r (D.run e r f X) (D.toll e r f X) v (D.run e r g X v) (D.toll e r g X v)
      ≤ 2*ρ δ * D.toll e r g X v + ρ δ * ρ (1/W^110) := by
  refine (h.need t _ _).trans ?_
  cash [h.cost_clock k c t] unfold [toll]


private theorem debit_step' (t : e.On v) :
    D.debit e r f X v + 2 * D.toll e r f X v ≤
      (e.dist r v).E (fun i => D.debit e r f X (e.wire v i)) + ρ (1/W^110) := by
  cash [h.debit_step t,h.spans_nonneg t]

theorem clock_d (k : D.Session S e r g X) (c : ClockClose δ f g) (v) :
    (D.run e r f X v).d (D.run e r g X v) ^ 2 ≤ ρ δ * ρ (W^7) := by
  have p := c.nonneg
  have z := h.good.principle_eps h.damp (fun v =>
      (D.run e r f X v).d (D.run e r g X v) ^ 2 +
        2*ρ δ * (D.debit e r f X v + D.debit e r g X v))
    (by legal)
    (show 0 ≤ 8*ρ δ * ρ (1/W^110) by rtrop)
    (4*ρ δ * ρ (W^6))
    (by
      intro v b; rw [D.run_off r f X b,D.run_off r g X b, Pt.d_self]
      cash [(h.debit_off b).2,(k.debit_off b).2])
    (by
      intro v t; atom_sum
      cash [e.need_step r (D.run e r f X) (D.run e r g X)
        (D.toll e r f X) (D.toll e r g X) v,
        h.need_clock k c t,k.need_clock h c.symm t,h.debit_step' t,k.debit_step' t])
    v
  rtrop [h.debit_nonneg v,k.debit_nonneg v]

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
