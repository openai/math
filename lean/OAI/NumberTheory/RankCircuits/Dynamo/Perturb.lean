module
public import OAI.NumberTheory.RankCircuits.Dynamo.Test

@[expose] public section
noncomputable section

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

private theorem forward_gap (t : e.On v) (Y b) :
    e.need r (D.run e 0 f X) (D.toll e 0 f X) v Y b ≤
    D.cost (e.tag r f v) Y - b +
    ρ (e.dist r v).c *
      (D.toll e 0 f X v + (D.run e 0 f X v).d (D.run e 0 f X (e.back v)) ^ 2 / 2 +
        (D.run e 0 f X v).d Y ^ 2 / 2) := by
  have g := h.seq.gap t Y
  unfold fid at g
  have s : ρ (e.gain r v) = 1 - ρ (e.dist r v).c := by
    rw [Template.gain,Scale.res_sub topS.mod_one (by trop),Scale.res_one]
  have p : 0 ≤ ρ (e.gain r v) ∧ 0 ≤ ρ (e.dist r v).c := by
    rtrop [h.good.bounds t h.damp]
  unfold Template.need deficit fid
  beta_reduce at g ⊢
  rw [h.good.E_split t h.damp,h.good.E_split t h.damp,
      show e.wire v .c = e.back v from rfl,h.good.cost_split D h.damp t]
  cash


theorem diameter {g : Fuel} {e' r'} (k : D.Session S e' r' g X)
    (eq : deep f = deep g) {u}
    (t : e.On v) (s : e'.On u) :
    (D.run e r f X v).d (D.run e' r' g X u) ≤ 2 * ρ (W^4) := by
  have b := h.ice_d t
  rw [show D.ice f X = D.ice g X by simp [ice,eq]] at b
  refine (Pt.d_triangle _ (D.ice g X) _).trans ?_
  rw [Pt.d_comm (D.ice g X)]
  cash [k.ice_d s]

private theorem need_seq (t : e.On v) :
    e.need r (D.run e 0 f X) (D.toll e 0 f X) v (D.run e r f X v) (D.toll e r f X v)
      ≤ ρ (W^11) * ρ r := by
  refine (h.forward_gap t _ _).trans ?_
  rw [toll,sub_self]
  have d := h.damp
  rtrop [h.seq.toll_le t,h.seq.diameter h.seq rfl t (h.good.back t),
    h.seq.diameter h rfl t t,h.good.bounds t d]

private theorem need_damp (t : e.On v) :
    e.need r (D.run e r f X) (D.toll e r f X) v (D.run e 0 f X v) (D.toll e 0 f X v)
      ≤ 0 := by
  refine (h.need t _ _).trans ?_
  rw [h.good.cost_split D h.damp t,toll,sub_nonpos]
  exact mul_le_of_le_one_left (Loss.nonneg ..) (by rtrop [h.good.bounds t h.damp])


variable {s : 𝕜}

theorem perturb (m : ρ W ≼ₐ[s] 1) (ε : ρ r ≺ₐ[s] 1) (v) :
    (D.run e r f X v).d (D.run e 0 f X v) ≺ₐ[s] 1 := by
  have z := h.good.compare h.damp
    (D.run e r f X) (D.run e 0 f X) (D.toll e r f X) (D.toll e 0 f X)
    (by legal) (by legal)
    (fun _ t => by rw [D.run_off _ _ _ t,D.run_off _ _ _ t])
    (show 0 ≤ 2 * (ρ (W^11) * ρ r) by rtrop [h.damp])
    (fun _ t => by cash [h.need_seq t,h.need_damp t]) v
  rtrop

/-- Wire distance is moderate, away from ignition or at large scale. -/
theorem wire_mod (m : ρ W ≼ₐ[s] 1) (t : e.On v)
    (c : e.mode v ≠ .ignite ∨ ρ J ≼ₐ[s] 1) (i : Pin) :
    (D.run e r f X v).d (D.run e r f X (e.wire v i)) ≼ₐ[s] 1 := by
  rcases c with k | k
  · rtrop [h.diameter h rfl t (h.good.wire_on t k i)]
  have b := (D.run e r f X v).d_triangle X (D.run e r f X (e.wire v i))
  rw [X.d_comm] at b
  rtrop [h.root_d v,h.root_d (e.wire v i)]


theorem need_close (m : ρ W ≼ₐ[s] 1) (t : e.On v)
    (c : e.mode v ≠ .ignite ∨ ρ J ≼ₐ[s] 1)
    {Y} (d : (D.run e r f X v).d Y ≺ₐ[s] 1) (b) (q : ℝˢ) :
    e.need q (D.run e r f X) (D.toll e r f X) v Y b =ₐ[s] D.toll e r f X v - b :=
  deficit_close _ _ d (h.wire_mod m t c) _ _

theorem perturb_toll (m : ρ W ≼ₐ[s] 1) (ε : ρ r ≺ₐ[s] 1)
    (t : e.On v) (c : e.mode v ≠ .ignite ∨ ρ J ≼ₐ[s] 1) :
    D.toll e r f X v =ₐ[s] D.toll e 0 f X v := by
  have d := h.perturb m ε v
  have a := h.need_close m t c d (D.toll e 0 f X v) r
  rw [Pt.d_comm] at d
  have b := h.seq.need_close m t c d (D.toll e r f X v) r
  rtrop [h.need_seq t,h.need_damp t]

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
