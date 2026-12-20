module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Closure

/-!
# Pole estimates via attaching an output
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] {A B C D E : W.Bundle}

variable {f : A.obj ⟶ₒ B.obj} {g : ∀ v, A.loc v ⟶ₜ B.loc v}
include R


variable {k l : ℝ}

theorem graphOn_le (X : A.obj.Cut) :
    (A.prod B).deg (f.graphOn X) ≤ A.deg X := by
  have hi : (f.graphOn X) ⊓ (A.obj.fst B.obj).ker = ⊥ := by
    apply le_bot_iff.mp
    intro p hp
    have he : p.1 = 0 := hp.2
    exact Prod.ext he (by rw [← (Obj.Hom.mem_graphOn.mp hp.1).2, he, map_zero]; rfl)
  simpa only [Obj.Hom.fst_map_graphOn] using! (R.fst A B).inject _ hi

variable {R}

theorem Wire.integral (h : R.Wire A B f g) : A.Integral B f := by
  rw [Bundle.Integral, Bundle.Fee, WithBot.coe_zero, add_zero]
  have e : (A.obj.id.prod f).map ⊤ = f.graph := by
    apply le_antisymm
    · exact Obj.Hom.map_le.mpr fun _ _ => rfl
    · intro p hp
      exact Obj.Hom.mem_map.mpr ⟨p.1,trivial,Prod.ext rfl hp⟩
  rw [← e]
  apply ((R.id A).prod h).inject
  exact le_bot_iff.mp fun x hx => congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)

/-- Cost of adjoining an output, also in the presence of spectator
coordinates. -/
theorem attach (h : A.Fee B f k) {w w'} (hw : R.Wire C A w w') (X) :
    C.deg X ≤ (C.prod B).deg ((f.comp w).graphOn X) + ↑k := by
  let p := (w.comp (C.obj.fst B.obj)).prod (C.obj.snd B.obj)
  have he : X.prod ⊤ ⊓ p.comap f.graph = (f.comp w).graphOn X := by
    ext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,trivial⟩,h.2⟩⟩
  have hj : p.map (X.prod ⊤) ⊔ f.graph =
      (⊤ : A.obj.Cut).prod ⊤ := by
    apply le_antisymm (fun _ _ => ⟨trivial,trivial⟩)
    rintro ⟨x,y⟩ -
    exact Cut.mem_sup.mpr ⟨_, p.map_mem (x := (0,y-f x)) ⟨X.zero_mem,trivial⟩,
      (x,f x), rfl, Prod.ext (show w 0 + x = x by simp) (sub_add_cancel ..)⟩
  have t := ((hw.comp (R.fst C B)).prod (R.snd C B)).grade (X.prod ⊤) f.graph
  rw [he, hj, R.deg_prod, R.deg_prod] at t
  apply (WithBot.add_le_add_iff_right
    (WithBot.add_ne_bot.mpr ⟨R.good_top A, R.good_top B⟩)).mp
  calc
    C.deg X + (A.deg ⊤ + B.deg ⊤) = C.deg X + B.deg ⊤ + A.deg ⊤ := by ac_rfl
    _ ≤ C.deg X + B.deg ⊤ + ((A.prod B).deg f.graph + ↑k) := add_le_add le_rfl h
    _ = C.deg X + B.deg ⊤ + (A.prod B).deg f.graph + ↑k := (add_assoc ..).symm
    _ ≤ _ := (add_le_add t (le_refl (↑k : WithBot ℝ))).trans_eq (add_right_comm ..)

/-- Two-stage circuit: pay to attach an f-output to the graph of u;
then retain only input and a designated output. -/
private theorem combineFee {u w w' z z'} {r : C.obj ⟶ₒ E.obj}
    (h : A.Fee B f k) (hu : C.Fee D u l)
    (hw : R.Wire (C.prod D) A w w')
    (hz : R.Wire ((C.prod D).prod B) E z z')
    (hr : ∀ x, z ((x,u x),f (w (x,u x))) = r x) :
    C.Fee E r (k+l) := by
  let X := (f.comp w).graphOn u.graph
  have hp := ((R.fst C D).comp (R.fst (C.prod D) B)).prod hz
  let p := ((C.obj.fst D.obj).comp ((C.obj ×ₒ D.obj).fst B.obj)).prod z
  have hi : X ⊓ p.ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨⟨x,y⟩,b⟩ hx
    have e : x = 0 := congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
    obtain ⟨rfl,rfl⟩ : u x = y ∧ (f.comp w) (x,y) = b := Obj.Hom.mem_graphOn.mp hx.1
    rw [e,map_zero, show ((0,0) : (C.prod D).obj) = 0 from rfl,map_zero]
    exact Cut.zero_mem _
  have hm : p.map X = r.graph := by
    apply le_antisymm
    · apply Obj.Hom.map_le.mpr
      rintro ⟨⟨x,y⟩,b⟩ hx
      obtain ⟨rfl,rfl⟩ : u x = y ∧ (f.comp w) (x,y) = b := Obj.Hom.mem_graphOn.mp hx
      exact (hr x).symm
    · intro t ht
      exact Obj.Hom.mem_map.mpr ⟨((t.1,u t.1),f (w (t.1,u t.1))),⟨rfl,rfl⟩,
        Prod.ext rfl ((hr t.1).trans ht)⟩
  rw [Bundle.Fee, WithBot.coe_add, ← add_assoc, ← hm]
  exact le_trans hu (add_le_add
    ((attach h hw _).trans (add_le_add (hp.inject X hi) le_rfl)) le_rfl)

variable (R)

theorem compFee (h : A.Fee B f k) {u} (hu : C.Fee A u l) :
    C.Fee B (f.comp u) (k+l) :=
  combineFee h hu (R.snd C A) (R.snd (C.prod A) B) (fun _ => rfl)

theorem addFee (h : A.Fee B f k) {u} (hu : A.Fee B u l) :
    A.Fee B (f+u) (k+l) :=
  combineFee h hu (R.fst A B)
    ((R.snd (A.prod B) B).add ((R.snd A B).comp (R.fst (A.prod B) B))) (fun _ => rfl)

theorem negFee (h : A.Fee B f k) : A.Fee B (-f) k := by
  simpa only [zero_add] using! R.compFee (R.id B).neg.integral h

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
