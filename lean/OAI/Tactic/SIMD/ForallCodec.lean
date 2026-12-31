module

public import OAI.Tactic.SIMD.Basic

/-!
Adapters to use the single-index `simd` tactic on goals quantifying
over types with a Codec. Inner parameters varying fastest.

E.g. for a goal `∀ (b : BitVec 4) (c : Bool), ...`,
try `refine all_codec₂ ?_; simd`.
-/

public section

namespace OAI.Tactic.SIMD

variable {α β γ : Type} [Codec α] [Codec β] [Codec γ]

@[expose] def AllCodec (p : α → Prop) : Prop :=
  ∀ i : Nat, i < 2^Codec.width α → p (Codec.decode (BitVec.ofNat _ i))

theorem all_codec {p : α → Prop} (h : AllCodec p) : ∀ a, p a := by
  intro a
  have := h (Codec.encode a).toNat (Codec.encode a).isLt
  simpa using this

theorem all_codec₂ {p : α → β → Prop}
    (h : AllCodec (fun x : β × α => p x.2 x.1)) : ∀ a b, p a b :=
  fun a b => all_codec h (b,a)

theorem all_codec₃ {p : α → β → γ → Prop}
    (h : AllCodec (fun x : γ × β × α => p x.2.2 x.2.1 x.1)) : ∀ a b c, p a b c :=
  fun a b c => all_codec h (c,b,a)

end OAI.Tactic.SIMD
