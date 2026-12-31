module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Strike

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Earn
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Will
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! Chest chime. -/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

private lemma pre {D : Ac} [Abel D]
    {A : Type*} [GeneralizedBooleanAlgebra A] {Ω : A}
    {V W X : D} {b : A → Mor W X} {K : A → Sb V} {J : A → Sb W}
    (anti : Antitone K) (c : Contrib Ω J b)
    (f : Mor V W) (h : ∀ m ≤ Ω, f.push (K m) ≤ J m) :
    Contrib Ω K (fun m => f ≫ₐ b m) where
  add := by
    constructor
    · rw [c.add.bot, Mor.seq_zero]
    · intro a b' d; rw [c.add.add d, Mor.seq_add]
  supp m := by rw [c.supp]
  kill m := by
    rw [← c.supp m, Mor.ker_seq, ← Mor.push_le_iff]
    exact (f.push_mono (anti inf_le_right)).trans ((h _ inf_le_left).trans (c.kill _))

variable [Serre.Available.{0}]

public theorem ringChimeProof [Strike] : Chime where
  assembly := by
    intros
    exact ⟨_, Strike.assembly ‹_› ‹_› ‹_› ‹_›⟩
  joint := by
    intro I B p U ci d A _ μ Ω j a x rx Z u v
    obtain ⟨_,ok,h⟩ := rx.prism_ready.view
    exact (Strike.assembly ci ok rx.toLive h Ω).ext
  natural := by
    intro I B p U ci d A _ μ Ω s c time j pos a b x y f rx ry H H' hx hy earns pays m
    obtain ⟨_,ox,vx⟩ := rx.prism_ready.view
    obtain ⟨_,oy,vy⟩ := ry.prism_ready.view
    have bx := Strike.assembly ci ox rx.toLive vx Ω
    have by' := Strike.assembly ci oy ry.toLive vy Ω
    let : LengthComplete (till U p).C :=
      inferInstanceAs (LengthComplete (PIT.resin U (bulbs p)).cat)
    refine (bx.extend (pre bx.anti by'.toContrib _ ?_) m).symm
    obtain ⟨u,e⟩ := Cabin.exists_echo rx.stable.iso ry.stable.iso (wireMap U p f)
    have pledge := e.pledge (Chest.earned_base rx.toLive ry.toLive earns) hx hy pays
    let : (wheel U p).U.CI := ci
    intro m hm
    exact Chest.earned_K0 rx.toLive ry.toLive earns e _ _
      (pledge.will rx.prism_ready.fenced ry.prism_ready.fenced time pos hm rx.flat.valid.pos.le)

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
