/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Rel

/-!
# Functional relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

namespace Obj.Sub

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

structure IsGraph (R : (X ×ₕ Y).Sub) (s : Obs G) : Prop where
  total : ∀ x : X.El s, ∃ y, x.pair y ∈ₕ R
  single : ∀ ⦃x : X.El s⦄ ⦃y z⦄, x.pair y ∈ₕ R → x.pair z ∈ₕ R → y = z

variable {R : (X ×ₕ Y).Sub}

theorem isGraph_iff :
    R.IsGraph s ↔ ⊤ ⊆[s] R.dom ∧ R.vert ⊆[s] ⊥ := by
  constructor
  · intro h
    exact ⟨fun x _ => mem_dom.mpr (h.total x), fun _ hy =>
      mem_bot.mpr (h.single (mem_vert.mp hy) (by simp))⟩
  · rintro ⟨h,k⟩
    refine ⟨fun _ => mem_dom.mp (h mem_top), ?_⟩
    intro x y z hy hz
    apply sub_eq_zero.mp (mem_bot.mp (k (mem_vert.mpr ?_)))
    rw [show El.pair 0 (y-z) = x.pair y - x.pair z by ext <;> simp]
    exact R.sub_mem hy hz

theorem IsGraph.atObs (h : R.IsGraph ⊤) (s : Obs G) : R.IsGraph s := by
  rw [isGraph_iff] at *
  exact ⟨.of_le (leAt_top.mp h.1), .of_le (leAt_top.mp h.2)⟩

theorem isGraph_of_iff (f : X.El s → Y.El s)
    (h : ∀ x y, x.pair y ∈ₕ R ↔ f x = y) : R.IsGraph s where
  total x := ⟨_,(h x _).mpr rfl⟩
  single := fun _ _ _ ha hb => ((h _ _).mp ha).symm.trans ((h _ _).mp hb)

namespace IsGraph

def run (h : R.IsGraph s) (x : X.El s) : Y.El s := (h.total x).choose

variable (h : R.IsGraph s)

theorem mem (x : X.El s) : x.pair (h.run x) ∈ₕ R := (h.total x).choose_spec

theorem mem_iff {x : X.El s} {y} : x.pair y ∈ₕ R ↔ h.run x = y :=
  ⟨fun k => h.single (h.mem _) k, by rintro rfl; exact h.mem x⟩

@[simp] theorem run_zero : h.run 0 = 0 := h.mem_iff.mp (by simp)
@[simp] theorem run_add (x y : X.El s) : h.run (x+y) = h.run x + h.run y := by
  apply h.mem_iff.mp
  have e : (x+y).pair (h.run x + h.run y) =
      x.pair (h.run x) + y.pair (h.run y) := by ext <;> simp
  rw [e]
  exact R.add_mem (h.mem x) (h.mem y)

@[simp] theorem run_neg (x : X.El s) : h.run (-x) = -h.run x :=
  eq_neg_of_add_eq_zero_left (by rw [← run_add]; simp)

@[simp] theorem run_sub (x y : X.El s) : h.run (x-y) = h.run x - h.run y := by
  simp [sub_eq_add_neg]

@[legal] theorem legal_run : Legal (@run G kx C s) := by
  legal_intro I X hX Y hY R hR h hh x hx
  obtain ⟨y,hy,m⟩ := Sub.lift_dom R x (fun i => mem_dom.mpr ((h i).total _))
  have e : (fun i => (h i).run (x i)) = y :=
    funext fun i => (h i).mem_iff.mp (m i)
  rw [e]
  exact plot_iff_legal.mpr hy

end IsGraph

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
