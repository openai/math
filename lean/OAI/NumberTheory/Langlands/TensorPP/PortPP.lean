module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.TensorPortBasic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Port actions in a tensor PP system

As for `CylAction.port`, with action of an explicit representative definitional.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {S : PP C} (T : TensorPP S.toRawPP) {X Y Z : C}

/-- Cylinder transport along a port. -/
def port (p : Port X Y) (x : S.pred X) : S.pred Y :=
  p.lift (fun P f => S.map f.hom (T.cyl P x)) (by
    intro P f Q g e h
    rw [← h, S.map_seq, T.cyl_iso])

theorem port_mk (P) (f : IsoA (X ⊗ₒ P) Y) (x : S.pred X) :
    T.port (.mk P f) x = S.map f.hom (T.cyl P x) := rfl

theorem port_ofIso (e : IsoA X Y) (x : S.pred X) :
    T.port (.ofIso e) x = S.map e.hom x := by
  rw [Port.ofIso, port_mk, IsoA.trans_hom, S.map_seq, T.cyl_unit]

@[simp] theorem port_refl (x : S.pred X) :
    T.port (.refl X) x = x := by
  rw [Port.refl, port_ofIso, IsoA.refl_hom, S.map_aid]

theorem port_inl (Y : C) (x : S.pred X) :
    T.port (.inl X Y) x = T.cyl Y x := by
  rw [Port.inl, port_mk, IsoA.refl_hom, S.map_aid]

theorem port_inr (X : C) (x : S.pred Y) :
    T.port (.inr X Y) x = T.lcyl X x := rfl

theorem port_trans (p : Port X Y) (q : Port Y Z) (x : S.pred X) :
    T.port (p.trans q) x = T.port q (T.port p x) := by
  cases p; cases q
  rw [Port.trans_mk, port_mk, port_mk, port_mk, IsoA.trans_hom, IsoA.trans_hom, S.map_seq, S.map_seq,
    ← T.cyl_assoc, IsoA.symm_hom, S.map_inv_hom, T.cyl_map]
  rfl

variable (p : Port X Y)

@[simp] theorem port_top : T.port p ⊤ = ⊤ := by
  cases p; rw [port_mk, cyl_top, S.map_hom_top]

@[simp] theorem port_bot : T.port p ⊥ = ⊥ := by
  cases p; rw [port_mk, cyl_bot, S.map_bot]

@[simp] theorem port_sup (x y : S.pred X) : T.port p (x ⊔ y) = T.port p x ⊔ T.port p y := by
  cases p; rw [port_mk, cyl_sup, S.map_sup]; rfl

@[simp] theorem port_inf (x y : S.pred X) : T.port p (x ⊓ y) = T.port p x ⊓ T.port p y := by
  cases p; rw [port_mk, cyl_inf, S.map_hom_inf]; rfl

theorem port_mono : Monotone (T.port p) :=
  fun _ _ h => inf_eq_left.mp (by rw [← port_inf, inf_eq_left.mpr h])

end OAI.NumberTheory.Langlands.TensorPP
