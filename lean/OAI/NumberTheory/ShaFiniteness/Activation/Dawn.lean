module

public import OAI.NumberTheory.ShaFiniteness.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Iris
public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
# Eye before charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace Plate

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}

def dawn (P : Plate D W s) (full : P.Full) (v : FinPlace D.K) (hv : Unram D.K v.1)
    {d : ℝ} (hd : 0 ≤ d) : P.Eye :=
  let k := (d + s.err v.1) * s.b
  have hk : 0 ≤ k := mul_nonneg (add_nonneg hd (s.err_nonneg _)) s.pos'.le
  have he : s.lo v.1 k = d := by
    rw [s.lo_pos _ hk, mul_div_cancel_right₀ _ s.pos'.ne', add_sub_cancel_right]
  { family := P.base
    v := v
    depth := d
    precision := k
    safe := ⊤
    depth_nn := hd
    precision_nn := hk
    power := by simpa only [he] using P.pow_lo v k
    sends a := full.sends_base_unram a.rat hv a.integral }

end Plate

namespace Activation.Scene

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

abbrev dawn (w : FinEmb d.K d.arena.p) {t : ℝ} (ht : 0 ≤ t) : c.P.Eye :=
  c.P.dawn c.full ⟨_,w⟩ d.arena.unram ht

end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
