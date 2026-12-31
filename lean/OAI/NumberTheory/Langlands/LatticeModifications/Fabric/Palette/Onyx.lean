module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Writable.Write
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Painting signed slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

open Transverse

variable {A : K}

/-- Local spectator selector. -/
structure Palette (A : K) where
  U : K
  V : K
  saw : Saw U V
  iso : IsoA (U ⊗ₒ V) A

namespace Palette

variable (P : Palette A)

inductive Out : {Z : K} → Mor A Z → Prop
  | row (t : ℝ) : Out (P.iso.inv ≫ₐ P.saw.row t)
  | full : Out (aid A)

theorem Out.comparable {B C : K} {f : Mor A B} {g : Mor A C}
    (i : P.Out f) (j : P.Out g) :
    (∃ a, f = g ≫ₐ a) ∨ (∃ a, g = f ≫ₐ a) := by
  cases i with
  | full => exact .inr ⟨_, (Mor.aid_seq _).symm⟩
  | row t =>
    cases j with
    | full => exact .inl ⟨_, (Mor.aid_seq _).symm⟩
    | row u =>
      rcases le_total t u with h|h
      · obtain ⟨a,e⟩ := P.saw.fac h
        exact .inl ⟨a, by rw [Mor.seq_assoc,e]⟩
      · obtain ⟨a,e⟩ := P.saw.fac h
        exact .inr ⟨a, by rw [Mor.seq_assoc,e]⟩

variable (T H)

def paints (a : Slice (H A)) : Prop :=
  ∃ (B : K) (f : Mor A B), P.Out f ∧ ArrowEq a.down (H.map f)


structure Onyx (p : T.pred (H A)) (a : Slice (H A)) : Prop where
  split : a.Split
  exact : T.map a.up ⊤ = p
  paint : P.paints H a

def onyx (p : T.pred (H A)) : Slice (H A) :=
  haveI : Nonempty (Slice (H A)) := ⟨.full _⟩
  Classical.epsilon (P.Onyx H T p)

theorem onyx_good (w : Writable H T) (g : P.saw.Good (T.pull H).mass)
    {p : T.pred (H A)} (q : (T.pull H).pred P.U)
    (cyl : (T.pull H).map P.iso.hom ((T.pull H).ten.cyl P.V q) = p) :
    P.Onyx H T p (P.onyx H T p) := by
  apply Classical.epsilon_spec
  obtain ⟨u,s,e⟩ := w.neg g q
  refine ⟨⟨_, H.map (P.iso.inv ≫ₐ P.saw.row (rk q)), u ≫ₐ H.map P.iso.hom⟩, ?_, ?_,
    _, _, .row _, .rfl⟩
  · dsimp [Slice.Split]
    rw [Mor.seq_assoc, ← H.map_seq, IsoA.hom_inv_seq, s]
  · dsimp
    rw [T.map_seq, e]
    exact cyl

end Palette
end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
