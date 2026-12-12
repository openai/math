module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Deck
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory

/-!
# Measurement skeleton for actual systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Deep Betti

def actualDeck [RealizationKit] (pp : PP) [SysFacts pp] :
    Deck pp (Geometric pp) tateSys where
  rat := sysRule pp ⊥
  alg := sysRule pp qbar
  natural := sysRule_natural pp bot_le
  natural' := sysRule_natural pp le_rfl
  geometric := rfl
  tate := reads_tateSys_bot pp .rat
  tate' := reads_tateSys pp le_rfl (fun x => x.prop)
  base r := (r.base_sys pp bot_le).symm
  et _ _ _ := rfl
  pad r _ _ := r.sys_pp ..

def SkeletonActual : Prop :=
  ∀ [StiffGeometry] (pp : PP) [pp.Spec], Skeleton pp (Geometric pp) tateSys

theorem SkeletonActual.assemblyStep [SysTheory] (h : SkeletonReady) :
    SkeletonActual :=
  fun pp _ => h (actualDeck pp)

end OAI.NumberTheory.Transcendence.MumfordTate.M
