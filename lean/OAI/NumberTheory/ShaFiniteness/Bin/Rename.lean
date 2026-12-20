module
public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
public import OAI.NumberTheory.ShaFiniteness.Op.Rename

/-!
# Branchwise renaming
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Script
open Filter OAI.NumberTheory.RankCircuits

set_option synthInstance.maxSize 4096

variable (D : Script) (e : Gate →* Gate)
def rename : D.Bop →+* D.Bop where
  toFun T σ := Op.rename e (T σ)
  map_add' _ _ := funext (fun _ => Op.rename_add ..)
  map_mul' _ _ := funext (fun _ => Op.rename_mul ..)
  map_zero' := funext (fun _ => Op.rename_zero ..)
  map_one' := funext (fun _ => Op.rename_one ..)

theorem rename_lift (T : D.R) : D.rename e (D.lift T) = D.lift (Op.rename e T) := rfl

variable {T : D.Bop}

theorem rename_pure (h : T.Pure) : D.rename e T = T :=
  funext (fun σ => Op.rename_pure e (h σ))

@[simp] theorem rename_pow (q d) :
    D.rename e (D.lift (D.pow q d)) = D.lift (D.pow q d) :=
  D.rename_pure e (fun _ => (D.scalar_pow ..).pure)

@[simp] theorem rename_proj (A) : D.rename e (D.proj A) = D.proj A :=
  D.rename_pure e (fun _ => by rw [D.proj_apply]; split; exact Op.pure_one; exact Op.pure_zero)

variable {D e}
theorem Bop.Rat.rename (h : T.Rat) (he : Function.Injective e) : (D.rename e T).Rat :=
  fun σ => (h σ).rename he

theorem Bop.IntegralAt.rename {q} {u : FinEmb D.K q} (h : T.IntegralAt u)
    (he : Function.Injective e) : (D.rename e T).IntegralAt u :=
  fun σ => (h σ).rename he

theorem Bop.BlockConst.rename {q} {u : FinEmb D.K q} (h : T.BlockConst u) :
    (D.rename e T).BlockConst u :=
  fun _ _ k => congrArg (Op.rename e) (h _ _ k)

end OAI.NumberTheory.ShaFiniteness.Script
