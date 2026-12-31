module

import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Kernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Drawer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Dust

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {d : Podium B} (t : Issuer d) (b : d.R.Back)

local notation "J" => d.speaker b

variable {X Y : B.N.op} {U K V : FB d.R.C.op}

/-- Assemble jointly across widths. -/
theorem spend (i : Mor K U) (p : Mor U K) (δ : Mor U V)
    (k : Mor X Y) (a : t.sys.op.pred Y)
    (π : Mor (J (d.wire X)) U) (l : Mor U (J (d.wire X)))
    (q : Mor (J (d.wire Y)) V)
    (split : i ≫ₐ p = aid K) (complex : i ≫ₐ δ = 0)
    (cover : l ≫ₐ π = aid U)
    (square : (J).map (d.wire.map k) ≫ₐ q = π ≫ₐ δ)
    (row : ∀ w, ((win w).map q).ker = cash t b a w)
    (ink : ∀ w, ((win w).map (π ≫ₐ (aid U - p ≫ₐ i))).ker =
      cash t b (t.sys.op.pre k a) w) :
    Strict i p δ := by
  apply strict_of_universal split complex
  intro Z f eq
  have h : ∀ w, ((win w).map (f ≫ₐ l)).range ≤ cash t b (t.sys.op.pre k a) w := by
    rw [cash_pre]
    intro w
    rw [← row,Mor.range_le_ker_iff, ← AF.map_seq,Mor.seq_assoc,square,Mor.seq_assoc,
      ← Mor.seq_assoc l,cover,Mor.aid_seq,eq,AF.map_zero]
  apply FB.ext
  intro w
  specialize h w

  rw [← ink,Mor.range_le_ker_iff,← AF.map_seq, Mor.seq_assoc, ← Mor.seq_assoc l, cover,
    Mor.aid_seq, Mor.seq_sub,Mor.seq_aid,AF.map_sub,sub_eq_zero] at h
  exact h.symm

theorem spend_mapped {K U V : d.armor.B.N}
    (i : Mor K U) (p : Mor U K) (δ : Mor U V)
    (k : Mor X Y) (a : t.sys.op.pred Y)
    (π : Mor (d.wire X) U) (l : Mor U (d.wire X))
    (q : Mor (d.wire Y) V)
    (split : i ≫ₐ p = aid K) (complex : i ≫ₐ δ = 0)
    (cover : l ≫ₐ π = aid U)
    (square : d.wire.map k ≫ₐ q = π ≫ₐ δ)
    (row : ∀ w, ((win w).map ((J).map q)).ker = cash t b a w)
    (ink : ∀ w, ((win w).map ((J).map (π ≫ₐ (aid U - p ≫ₐ i)))).ker =
      cash t b (t.sys.op.pre k a) w) :
    Strict ((J).map i) ((J).map p) ((J).map δ) := by
  apply spend t b _ _ _ k a ((J).map π) ((J).map l) ((J).map q)
  · rw [← AF.map_seq,split,AF.map_aid]
  · rw [← AF.map_seq,complex,AF.map_zero]
  · rw [← AF.map_seq,cover,AF.map_aid]
  · rw [← AF.map_seq,square,AF.map_seq]
  · exact row
  · intro w
    simp only [← ink, AF.map_seq, AF.map_sub, AF.map_aid]

omit [GenericKit] [Wires.ExtensionKit] in
theorem receipt {C D : Ac} [Abel D] (G : AF C D) {A K U : C}
    (i : Mor K U) (p : Mor U K) (π : Mor A U) (split : i ≫ₐ p = aid K) :
    (G.map π).pull (G.map i).range =
      (G.map (π ≫ₐ (aid U - p ≫ₐ i))).ker := by
  have h : i ≫ₐ (aid U - p ≫ₐ i) = 0 := by
    rw [Mor.seq_sub,Mor.seq_aid, ← Mor.seq_assoc,split,Mor.aid_seq,sub_self]
  rw [AF.map_seq,Mor.ker_seq]
  apply congrArg
  refine le_antisymm (Mor.range_le_ker_iff.mpr (by rw [← AF.map_seq,h,AF.map_zero])) ?_
  intro x hx
  change (G.map (aid U - p ≫ₐ i)) x = 0 at hx
  rw [AF.map_sub, AF.map_aid,AF.map_seq,
    Mor.sub_apply,Mor.aid_apply,Mor.seq_apply,sub_eq_zero] at hx
  exact ⟨_,hx.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
