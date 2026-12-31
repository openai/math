module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Signal

/-!
# Producing dyes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Mirror
open scoped Ac

variable {L : Ac.{0}} [Tensor L] {I : Type} {U : UFrame I}
  {A : I → Gear} {z : ∀ i, TFun L (A i).N}
  {B : Bench} {s : Socket B} {D : Depot s.palet} {θ : TFun L B.N}
  {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]

namespace Round.Signal

variable {r : Round D θ U A z} {G : Palet N C} {F : TFun L N}
  (c : r.Signal G F) {X Y : L}
theorem dye :
    ∃ (d : Dye D.shop G) (q : TI (r.script.write.seq d.f) F),
      ∀ {X} (x : s.palet.Cut (θ X)), D.sal x →
        c.Posted x (G.map (q.app X).hom (d.sp (X := r.script.write X) x)) := by
  classical
  obtain ⟨h,j⟩ := c.cable
  have b : Function.Bijective r.script.write.obj := r.bij
  obtain ⟨f,rfl,j'⟩ := h.extend b
  replace j : ∀ {X Y} (u : Mor (r.script.write X) (r.script.write Y)),
      c.Fits (D.ink.incl.map u) (f.map u) :=
    fun u => eq_of_heq (j' u) ▸ j u
  let pay (X) (x : s.palet.Cut (θ X)) : G.Cut (f (r.script.write X)) :=
    if p : D.sal x then (c.posted p).choose else ⊥
  obtain ⟨sp,eq⟩ := along_bij (fun X => D.g.Cut X → G.Cut (f X)) b pay
  have good (X) (x : D.g.Cut (r.script.write X)) (p : D.shop.sal x) :
      c.Posted x (sp _ x) := by
    rw [eq]
    unfold pay
    erw [dite_eq_left p]
    exact (c.posted p).choose_spec
  have leads {X Y} (x : D.g.Cut X) (y : D.g.Cut Y) (a : Mor X Y)
      (p : D.shop.sal x) (q : D.shop.sal y) (l : D.g.Leads x a y) :
      G.Leads (sp _ x) (f.map a) (sp _ y) := by
    obtain ⟨X,rfl⟩ := b.2 X
    obtain ⟨Y,rfl⟩ := b.2 Y
    exact (good X x p).leads (good Y y q) (j a) l
  have natural {X Y} (e : IsoA X Y) (x) (p : D.shop.sal x) :
      G.map (f.map e.hom) (sp _ x) = sp _ (D.g.map e.hom x) := by
    apply le_antisymm (leads _ _ _ p (D.shop.map _ p) le_rfl)
    rw [← G.map_iso_le (f.iso e).inv_isIso]
    change _ ≤ G.map _ (G.map (f.iso e).hom _)
    rw [G.map_hom_inv]
    exact leads _ _ e.inv (D.shop.map _ p) p (le_of_eq (D.g.map_hom_inv e x))
  have wrap {X} (x : D.g.Cut X) (p : D.shop.sal x) (Y) :
      sp _ (D.g.wr x Y) = G.map (f.mul X Y).hom (G.wr (sp _ x) (f Y)) := by
    obtain ⟨X,rfl⟩ := b.2 X
    obtain ⟨Y,rfl⟩ := b.2 Y
    let e := r.script.write.mul X Y
    suffices G.map (f.map e.hom) (sp _ (D.g.wr x (r.script.write Y))) =
        G.map (f.map e.hom) (G.map (f.mul _ _).hom (G.wr (sp _ x) _)) by
      apply le_antisymm <;> rw [← G.map_iso_le (f.map_isIso e.hom_isIso)]
      exacts [this.le,this.ge]
    rw [natural e _ (D.shop.wr p _), ← G.map_seq]
    exact (good (X ⊗ₒ Y) _ (D.shop.map _ (D.shop.wr p _))).unique ((good X _ p).wrap Y)
  refine ⟨{ f := f, sp := sp _, rank := ?_, size := ?_, paid := ?_,
            leads := leads _ _ _, wr := wrap _ }, TI.refl _, ?_⟩
  · intro X
    obtain ⟨X,rfl⟩ := b.2 X
    have t : G.size (X:=f (r.script.write X)) ⊤ / G.W =
        s.palet.size (X:=θ X) ⊤ / s.palet.W := c.top.size
    rw [G.size_top, s.palet.size_top, mul_div_cancel_left₀ _ G.pos.ne',
      mul_div_cancel_left₀ _ s.palet.pos.ne'] at t
    exact t
  · intro X
    obtain ⟨X,rfl⟩ := b.2 X
    intro x p
    exact (good X x p).size
  · intro X Y
    obtain ⟨X,rfl⟩ := b.2 X
    obtain ⟨Y,rfl⟩ := b.2 Y
    intro a p
    exact (good Y _ (D.shop.map a (D.shop.top _))).unique
      (post_paid _ a.property (j a) p) |>.symm
  · intro X x p
    change c.Posted x (G.map (aid _) _)
    rw [G.map_aid]
    exact good X x p

end Round.Signal
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
