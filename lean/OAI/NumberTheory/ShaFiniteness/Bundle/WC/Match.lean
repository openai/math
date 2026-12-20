module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC

/-! Compatibility of labels on a common face. -/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.WC
open Bundle
variable {V : Type} {wt : V → ℝ} {W : WC wt} {F : W.Face}

structure Coat.Matches (c d : W.Coat F) : Prop where
  integral : c.bundle.Integral d.bundle F.obj.id
  inv : d.bundle.Integral c.bundle F.obj.id
  sync (v) : c.bundle.Sync d.bundle F.obj.id v (F.loc v).id

namespace Coat.Matches
variable [W.Sound] {c d e : W.Coat F}

@[refl] theorem refl (c : W.Coat F) : c.Matches c :=
  ⟨c.bundle.integral_id,c.bundle.integral_id, fun v => (c.bundle.spec_id v).sync⟩

@[symm] theorem symm (h : c.Matches d) : d.Matches c :=
  ⟨h.inv,h.integral,fun v => (h.sync v).inverse
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

theorem trans (h : c.Matches d) (k : d.Matches e) : c.Matches e :=
  ⟨without_expected_type k.integral.comp h.integral,without_expected_type h.inv.comp k.inv,
   fun v => without_expected_type (k.sync v).comp (h.sync v)⟩

theorem degree (h : c.Matches d) (X) : c.bundle.deg X = d.bundle.deg X := by
  symm
  have p := h.integral.map_iso h.inv (fun _ => rfl) (fun _ => rfl) X
  erw [Stage.Obj.Hom.id_map] at p; exact p

end OAI.NumberTheory.ShaFiniteness.WC.Coat.Matches
