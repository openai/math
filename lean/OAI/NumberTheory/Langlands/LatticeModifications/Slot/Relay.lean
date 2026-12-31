module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Loom
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Swatch relay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y W : N}

variable {R : WireSys N} (e : S.Emb R)

theorem Swatch.emb {x : S.pred (X ⊗ₒ Y)} (h : Swatch x) : Swatch (e x) := by
  induction h with
  | cyl => rw [e.app_cyl]; exact .cyl _
  | lcyl => rw [e.app_lcyl]; exact .lcyl _
  | inf _ _ i j => rw [e.app_inf]; exact .inf i j
  | sup _ _ i j => rw [e.app_sup]; exact .sup i j

theorem Patch.emb {x : S.pred ((X ⊗ₒ Y) ⊗ₒ W)} (h : Patch x) : Patch (e x) := by
  induction h with
  | cyl hx => rw [e.app_cyl]; exact .cyl (hx.emb _)
  | lcyl => rw [e.app_lcyl]; exact .lcyl _
  | inf _ _ i j => rw [e.app_inf]; exact .inf i j
  | sup _ _ i j => rw [e.app_sup]; exact .sup i j

theorem Quilted.emb {x : S.pred (X ⊗ₒ Y)} (h : Quilted x) : Quilted (e x) := by
  intro ε he
  obtain ⟨W,a,b,le,pos,p,hp,err⟩ := h ε he
  refine ⟨W,e a,e b,e.app_le_app.mpr le, by rwa [e.rk_app,e.rk_app], e p, hp.emb e, ?_⟩
  rwa [← emb_stitch, e.dist_app,e.rk_app,e.rk_app]

theorem Swatch.ul {I : Type*} {U : UFrame I} {T : I → WireSys N} (Q : WireSys.UL U T S)
    {x : S.pred (X ⊗ₒ Y)} (h : Swatch x) :
    ∃ a, Q.cls a = x ∧ ∀ i, Swatch (a i) := by
  induction h with
  | cyl x => obtain ⟨a,rfl⟩ := Q.surj x; exact ⟨_,Q.cls_cyl Y a,fun _ => .cyl _⟩
  | lcyl x => obtain ⟨a,rfl⟩ := Q.surj x; exact ⟨_,Q.cls_lcyl X a,fun _ => .lcyl _⟩
  | inf _ _ i j =>
    obtain ⟨a,rfl,ha⟩ := i
    obtain ⟨b,rfl,hb⟩ := j
    exact ⟨_, Q.cls_inf a b, fun k => .inf (ha k) (hb k)⟩
  | sup _ _ i j =>
    obtain ⟨a,rfl,ha⟩ := i
    obtain ⟨b,rfl,hb⟩ := j
    exact ⟨_, Q.cls_sup a b, fun k => .sup (ha k) (hb k)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
