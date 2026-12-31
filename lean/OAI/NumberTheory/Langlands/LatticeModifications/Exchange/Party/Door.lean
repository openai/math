module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Dance
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Arch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe

/-!
# Gate kernel loss under batching
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open CategoryTheory.Langlands

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

variable {I J : Type} [Finite I] [Finite J]

abbrev postGate (a : I → x.ix) (i : I) (gate : Gate (a i)) : Gate (pack a) :=
  ⟨gate.input, gate.battery, gate.f ≫ₐ gate.battery ◁ₐ (rack a).incl i⟩

abbrev unitGate {i : x.ix} (gate : Gate i) : Gate (one i) :=
  ⟨gate.input, gate.battery, gate.f⟩

variable [TensorExact S] (Ω : M)

theorem loss_postGate (a : I → x.ix) (i : I) (gate : Gate (a i)) (j : ix y) :
    gateLoss g.batch Ω (postGate a i gate) j =
      gateLoss g.batch Ω (unitGate gate) j := by
  have h : (w j ◁ₐ (rack a).incl i).pull (K g j (pack a) Ω) =
      K g j (one (a i)) Ω :=
    (kerX g a j Ω).pull_incl i
  change rk ((w j ◁ₐ (gate.f ≫ₐ _)).pull (amp _ (K g j (pack a) Ω))) = _
  rw [wl_seq, Mor.seq_pull, pull_amp, h]
  rfl

omit [Measured S] in
private theorem amp_left {X X' Y : S}
    (B : S) (f : Mor X X') {U V}
    (h : (f ▷ₐ Y).Sends U V) :
    (f ▷ₐ (B ⊗ₒ Y)).Sends (amp B U) (amp B V) := by
  rw [Mor.sends_iff_pull, Arch.pull_amp_left]
  exact Mor.push_mono _ (AF.sub_mono _ (Mor.sends_iff_pull.mp h))

theorem loss_splitY (b : J → y.ix) {i : ix x} (gate : Gate i) :
    gateLoss g.batch Ω gate (pack b) =
      ∑ᶠ j, gateLoss g.batch Ω gate (one (b j)) := by
  have h : Fans (splitY b (gate.battery ⊗ₒ w i))
      (amp gate.battery (K g (pack b) i Ω))
      (fun j => amp gate.battery (K g (one (b j)) i Ω)) :=
    ⟨fun j => amp_left gate.battery ((rack b).proj j) ((kerY g b i Ω).proj j),
     fun j => amp_left gate.battery ((rack b).incl j) ((kerY g b i Ω).incl j)⟩
  exact ((linesY b gate.f).pull h).rank

theorem loss_pack (b : J → y.ix) (a : I → x.ix) (i : I) (gate : Gate (a i)) :
    gateLoss g.batch Ω (postGate a i gate) (pack b) =
      ∑ᶠ j, gateLoss g Ω gate (b j) := by
  rw [loss_postGate, loss_splitY]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
