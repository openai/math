module
public import OAI.NumberTheory.RankCircuits.Carillon.Drain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

variable (D : Instrument E V)
variable (r : Row) (t : ℝˢ) (x : Vec)

def peal : Loss V :=
  D.dense (axial E r t x) + topS.res hedge • D.dense (j E r t)

variable [A.BoxCompact]

/-- Proximal probe for duration a. -/
def knock (a : ℝˢ) (X : V.Pt) : V.Pt :=
  (topS.res a • D.peal r t x).prox .unary (fun _ => X)

@[trop_unfold] abbrev earlyTime := ((Q 500)^600)⁻¹
@[trop_unfold] abbrev lateTime := ((Q 500)^300)⁻¹

structure ProbeResult (k : ℕˢ) (X Y : V.Pt) : Prop where
  drains : D.Drains X Y
  tune : D.InTune r t Y
  b1 : x = hsingle (markCol (wick k)) 1 →
    D.pitchAt r t x X - D.pitchAt r t x Y ≤ₐ[gS.v]
      8 * (D.rateAt r t X - D.rateAt r t Y)

/-- Local B1 probe hypothesis: short knocks off a burn node
have NS readings and, on a specified live axis, the drop
is controlled by the drop in rate. -/
def HasStrike (S : V.Pt) (P : Sync.Play V) : Prop :=
  ∀ {p : Permit} {f c r t X}, RetireOK p.retire →
    D.Fired p S (.burn f c) X → f.Has r t → Steady P p.retire X →
    ∀ x, gS.Mod (hvnorm x) →
    ∀ a, a = lateTime ∨ a = earlyTime →
      D.ProbeResult r t x p.retire X (D.knock r t x a X)

structure ProbeGood (X Y : V.Pt) (a : ℝˢ) : Prop where
  near : dsq X Y ≤ a * Q 500
  test (Z) : D.rateAt r t Z ≤ Q 480 → dsq X Z ≤ a * ((Q 500)^180)⁻¹ →
    D.pitchAt r t x Y ≤ D.pitchAt r t x Z + ((Q 500)^140)⁻¹

theorem probe_good {a : ℝˢ} (lo : earlyTime ≤ a) (hi : a ≤ lateTime)
    (X : V.Pt) (cap : D.rateAt r t X ≤ Q 480) (pitch : D.pitchAt r t x X ≤ Q 480) :
    D.ProbeGood r t x X (D.knock r t x a X) a := by
  let Y := D.knock r t x a X
  let c := (topS.res a).val
  have cb : a/2 ≤ c ∧ c ≤ 2*a := by unfold c; xrtrop
  have pc : 0 < topS.res a := by rtrop
  have pk : 0 < topS.res hedge := by rtrop
  have trial (Z : V.Pt) (h : D.rateAt r t Z ≤ Q 480) :
      c * D.pitchAt r t x Y + dsq X Y / 2 ≤
        c * (D.pitchAt r t x Z + (Q 800)⁻¹) + dsq X Z / 2 := by
    have obj :
        (topS.res a • D.peal r t x) Y + Y.d X ^ 2/2 ≤
          (topS.res a • D.peal r t x) Z + Z.d X ^ 2/2 := by
      simpa only [fid_diag] using!
        (topS.res a • D.peal r t x).prox_le .unary (fun _ => X) Z
    rw [Y.d_comm X,Z.d_comm X] at obj
    simp only [peal,Loss.smul_apply,Loss.add_apply,max_eq_left pc.le,max_eq_left pk.le] at obj
    unfold rateAt at h
    unfold c pitchAt dsq len
    xrtrop only [h,obj,pc,pk]
  change D.ProbeGood r t x X Y a
  constructor
  · xtrop only [lo,cb,trial X cap,pitch,len_self X]
  intro Z capZ near
  xtrop only [lo,cb,trial Z capZ,near]

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
