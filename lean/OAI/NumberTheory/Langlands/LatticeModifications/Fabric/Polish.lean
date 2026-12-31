module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.EnamelPad
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Polished enamel solves all equations with static glazes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}

variable {r : Book K Badges}

/-- Includes fuel hypothesis for the local palette. -/
structure Polish (T : WireSys N) (ρ : K → ℝ) (g : Chart (m.pad r) H) (B : Badges) : Prop
    extends Shine T g B where
  laid : Inlaid T ρ g
  write : Writable H T
  saw {c : Cell Badge} : c.Fits B → c.G ≠ ∅ →
    (colors m r ρ c).saw.Good (T.pull H).mass

namespace Polish

variable {ρ : K → ℝ} {g : Chart (m.pad r) H}
  (p : Polish T ρ g B)
include p

theorem flat : g.weave.Flat B :=
  fun A a i => plain_flat g p.qt a (p.laid.empty A) i

theorem empty (A : Badges) :
    (g.signed ⟨A, ∅⟩).proj = (g.col ⟨A, ∅⟩).proj := by
  rw [p.laid.empty A]
  exact plain_proj g p.valid0

variable [FurnaceKit]

theorem onyx (f : c.Fits B) (h : c.G ≠ ∅) :
    (colors m r ρ c).Onyx H T (solution T (g.col c) (g.test c)) (g.signed c) := by
  rw [p.laid.dark h]
  obtain ⟨q, hq⟩ := solution_cyl T g (p.qt.row f)
  exact (colors m r ρ c).onyx_good H T p.write (p.saw f h) q hq

theorem bright : Bright T g B where
  toShine := p.toShine
  solves {c} f := by
    by_cases h : c.G = ∅
    · obtain ⟨A, G⟩ := c
      change G = ∅ at h
      subst G
      rw [p.laid.empty]
      exact plain_solves g T p.valid0 p.qt f.sub
    · exact ⟨(p.onyx f h).split, (p.onyx f h).exact⟩

end Polish

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
