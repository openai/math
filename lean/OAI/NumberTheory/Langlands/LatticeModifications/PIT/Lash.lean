module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Chest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Offset
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Lashing in a battery

A battery can be fed to the cells of a chest independently
of their auxiliary batteries. Carrying cell prices then matches
whiskering the aggregate price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open scoped Ac

variable {B : Bench} {p : Lamp B}

theorem Lamp.Bright.wr_swap {X : B.N} (k : p.Bright) (U : p.Cut X) (Y Z : B.N) :
    (p.eval.map (tSwapRight X Y Z).hom).push (p.wr (p.wr U Y) Z) = p.wr (p.wr U Z) Y := by
  have h : Function.Injective (p.eval.map (tAssoc X Z Y).hom).push :=
    Function.LeftInverse.injective ((p.eval.iso (tAssoc X Z Y)).hom_monic.pull_push)
  apply h
  rw [k.wr_assoc, ← Mor.seq_push, ← p.eval.map_seq,tSwapRight_assoc,p.eval.map_seq,
    Mor.seq_push,k.wr_assoc,k.wr_iso]

namespace Chest

variable {J : Type} [Fintype J] {X D : J → B.N} {x : B.N} (a : Chest B X D x)

def lash (E : B.N) : Chest B (fun j => X j ⊗ₒ E) D (x ⊗ₒ E) :=
  ⟨(a.cable.map (tRight E)).via fun _ => tSwapRight ..⟩

theorem lash_incl (E : B.N) (j) :
    (a.lash E).cable.incl j =
      (tSwapRight ..).hom ≫ₐ a.cable.incl j ▷ₐ E := rfl

theorem wr (k : p.Bright) (U : ∀ j, p.Cut (X j)) (E : B.N) :
    p.wr (a.carry p U) E = (a.lash E).carry p (fun j => p.wr (U j) E) := by
  simp only [carry, Cable.finset, k.wr_finset, k.wr_push]
  congr 1
  funext j
  change (p.eye.active.wr (p.eval.map (a.cable.incl j)) _).push _ =
    (p.eval.map ((a.lash E).cable.incl j)).push _
  rw [lash_incl,p.eval.map_seq,Mor.seq_push,k.wr_swap,p.eye.active.wr_passive]

end Chest

namespace Spat

variable {X Y D : B.N} (s : Spat B X Y D)

def lash (E : B.N) : Spat B (X ⊗ₒ E) (Y ⊗ₒ E) (D ⊗ₒ E) :=
  ⟨B.A.wr s.l E, B.A.wr s.r E⟩

theorem lash_debt (k : p.Good) (U : p.Cut X) (V : p.Cut Y) (E : B.N) :
    (s.lash E).debt p (p.wr U E) (p.wr V E) = s.debt p U V * B.rank E := by
  simp only [debt,lash,left,right,p.eye.map_wr, ← k.bright.wr_push]
  exact k.ν_defect_wr ..

theorem lash_kernel (k : p.Good) (E : B.N) :
    (s.lash E).kernel p = s.kernel p * B.rank E := by
  simp only [kernel,lash,right,p.eye.map_wr]
  rw [← k.bright.wr_ker, k.ν_wr]

theorem lash_slack (k : p.Good) (E : B.N) :
    (s.lash E).slack p = s.slack p * B.rank E := by
  simp only [slack,lash,right, ← p.gap_top]
  rw [← k.bright.wr_range_map, ← k.bright.wr_top]
  exact k.ν_defect_wr ..

end Spat

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
