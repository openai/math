module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Decomposition
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Tau
import OAI.NumberTheory.Transcendence.MixedTate.DAK.Diagonal

/-!
# K theory probe splitting
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory Stable

variable {F : RingProbe}

lemma unitTrace (u : UnitsQiso) (c : EtProbe F) (g : Geometric F) (M : RingKModel) :
    F.Weq M.unitTrace := by
  rw [M.unitTrace_eq]
  exact F.weq_comp (F.qiso _ u) (F.weq_comp (Diagonal.tor g) (c.traceGL M))

namespace Cube

def ch (M : RingKModel) (n) : Q n ⟶ M.K :=
  σ n ≫ M.unitTrace

def enter (M : RingKModel) (F : RingProbe) (d : ℤ) (n : ℕ) :
    crossed F n d →+ F.H M.K d :=
  (F.map (ch M n) d).comp (crossed F n d).subtype.toAddMonoidHom

theorem split_K (u : UnitsQiso) (c : EtProbe F) (g : Geometric F) (M : RingKModel) (d : ℤ) :
    Splitting (enter M F d) := by
  have e : enter M F d = fun n => (F.map M.unitTrace d).comp (inclusion F d n) := by
    funext n; rw [enter,ch,F.map_comp]; rfl
  rw [e]
  exact (decomposition g d).post _ (unitTrace u c g M d)

end Cube
end OAI.NumberTheory.Transcendence.MixedTate.DAK
