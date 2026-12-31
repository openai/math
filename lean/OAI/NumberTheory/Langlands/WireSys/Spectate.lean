module

public import OAI.NumberTheory.Langlands.TensorPP.Spectate
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Adding a spectator on the left in a wire system
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C] (W : WireSys C) (H : C) (h : W.mass H = 1) {X Y : C}

private theorem rk_map_iso_aux (e : IsoA X Y) (p : W.pred X) :
    rk (W.map e.hom p) = rk p := by
  have h := W.len.add e.hom p
  rw [W.toPP.pre_hom_bot, inf_bot_eq, W.len.bot, zero_add] at h
  exact h.symm

/-- Prepend a fixed spectator H to the wires. To keep the same rank
on predicates we ask for mass 1. `W.spectate H h` inherits completeness,
but in general will *not* inherit independence.
-/
@[instance_reducible] def spectate (H : C) (h : W.mass H = 1) : WireSys C where
  toRankPP := W.toRankPP.pull (tLeft H)
  ten := W.ten.spectate H
  len_unit := by change W.mass (H ⊗ₒ tUnit C) = 1; rw [mass_tensor, h, mass_unit, mul_one]
  len_cyl Y X p := by
    change W.pred (H ⊗ₒ X) at p
    change rk (W.ten.cyl12 Y p) = rk p * W.mass (H ⊗ₒ Y)
    rw [TensorPP.cyl12, W.rk_map_iso_aux, rk_cyl, mass_tensor, h, one_mul]

instance [W.Complete] : (W.spectate H h).Complete :=
  ⟨fun X => inferInstanceAs (CompleteSpace (W.pred (H ⊗ₒ X)))⟩

/-- Broadcast old cuts to the system with a spectator. On predicates this
is `W.ten.lcyl H`. -/
def spectateEmb : W.Emb (W.spectate H h) where
  toHom := W.ten.lcylMate H
  app_cyl Y X p := by exact W.ten.compat_spectate H Y p
  rk_app {X} p := by
    change rk (W.ten.lcyl H p) = rk p
    rw [TensorPP.lcyl, W.rk_map_iso_aux, rk_cyl, h, mul_one]

@[simp] theorem mass_spectate (X : C) : (W.spectate H h).mass X = W.mass X :=
  ((W.spectateEmb H h).mass_eq X).symm

end OAI.NumberTheory.Langlands.WireSys
