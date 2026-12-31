module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Writable
public import OAI.NumberTheory.Langlands.Transverse.Saw.Good.SawSharp
import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Writing transverse cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac


open Transverse

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y : K}

namespace Writable

private theorem mass {S U : WireSys K} (e : S.Spec U) : S.mass = U.mass := by
  funext Z
  have h := e.rk_sp (⊤ : S.pred Z)
  rw [e.sp_top] at h
  exact h.symm

theorem neg (w : Writable H T)
    {s : Saw X Y} (hs : s.Good (T.pull H).mass) (p : (T.pull H).pred X) :
    ∃ u, u ≫ₐ H.map (s.row (rk p)) = aid _ ∧ T.map u ⊤ = (T.pull H).ten.cyl Y p := by
  apply w.row
  intro S e he
  rw [e.sp_cyl, ← e.rk_sp p]
  exact Saw.Good.row (mass e ▸ hs) (he p)

theorem pos (w : Writable H T)
    {s : Saw X.op Y.op} (hs : s.Good (T.pull H).op.mass) (p : (T.pull H).pred X) :
    let n := (T.pull H).mass X - rk p
    let f : Mor _ (X ⊗ₒ Y) := (s.row n).unop
    ∃ d, H.map f ≫ₐ d = aid _ ∧ T.pre d ⊥ = (T.pull H).ten.cyl Y p := by
  dsimp only
  apply w.col
  intro S e he
  rw [e.sp_cyl, ← e.rk_sp p, mass e]
  exact Saw.Good.col (mass e.op ▸ hs) (he p)

end Writable
end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
