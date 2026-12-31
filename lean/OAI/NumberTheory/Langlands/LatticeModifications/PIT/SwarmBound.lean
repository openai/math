module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TapeSea
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBound
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tonnage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Swarm cost bound

Positive foundation gives bounded raw swarm costs using uniform mark
bounds. In particular raw-length bound in a bare dock.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {z : Qty} {a : Batch M.N}

theorem Stamping.ambient (x : Stamping a) (i) (hx : x.Right i) (k : (p i).Full) :
    (p i).ν (glow p a i) =
      x.skiff.total i (fun A => (p i).ν ((p i).eval (M.V i A))) := by
  refine ((p i).ν_cable ((x.start i hx).cord (p i))).trans ?_
  unfold RigSkiff.total
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [RigSkiff.load,Finset.union_empty,k.ν_eval,k.ν_eval,Bench.rank_tensor,mul_assoc]

theorem Aboard.ambient (k : Aboard s p) (h : Swarm s z a) :
    ∃ c, ∀ᶠ i in s.U.f, (p i).ν (glow p a i) ≤ c := by
  obtain ⟨x,hx⟩ := h.floats
  obtain ⟨c,t⟩ := k.cost_bound z
  have b := RigSkiff.total_bound (a:=x.skiff) (s:=s) (δ:=max c 0)
    (f:=fun i A => (p i).ν ((p i).eval (M.V i A))) fun A m e =>
      (t A m (hx.roll k.toAdjusted A m e).1).mono fun _ g =>
        (div_le_iff₀ ((s.s _).unit_pos _)).mp (le_max_of_le_left g)
  obtain ⟨r,w⟩ := hx.bound
  refine ⟨max c 0 * r, ?_⟩
  filter_upwards [b,w,hx.right] with i g d e
  rw [x.ambient i e (k.full i)]
  exact g.trans (mul_le_mul_of_nonneg_left d (le_max_right ..))

theorem Bare.Dock.value (g : Bare.Dock s p) (i) (X : (p i).C) :
    len _ X = (p i).ν X := by
  rw [Lamp.ν,Lamp.deep,g.factor,one_mul,g.depth,Mor.range_zero]
  exact (len _).isIso ((Mor.monic_iff_ker.mpr (Sb.ker_proj _)).isIso (Sb.proj_epic _))

theorem Bare.Dock.glow_bound (g : Bare.Dock s p) (h : Swarm s z a) :
    ∃ c, ∀ᶠ i in s.U.f, len _ (glow p a i) ≤ c :=
  let ⟨c,t⟩ := g.aboard.ambient h
  ⟨c,t.mono fun i e => (g.value i _).le.trans e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
