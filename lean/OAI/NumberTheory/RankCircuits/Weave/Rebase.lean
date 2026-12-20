/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Mesh
public import OAI.NumberTheory.RankCircuits.Lens.Horizontal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace RadialView
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

def recip (P : RadialView V) (x : ℝˢ) : V ⟶ₕ V :=
  if 0 < x then P x⁻¹ else Hom.id V

@[legal] theorem legal_recip : Legal (@recip G _ C) := by unfold recip; legal

variable {P : RadialView V} {s t : Slot}

theorem On.recip_fcut (p : P.On s.a s.b) (x) :
    P.recip (s.a⁻¹ * x) = P (s.fcut x) := by
  rcases le_total x (s.a / s.b) with h|h
  · rw [p.of_ge (Slot.fcut_of_le s.lt.le le_rfl h),recip]
    split
    · apply p.of_ge
      have m := mul_le_mul_of_nonneg_left h (by trop : 0 ≤ s.a⁻¹)
      rw [←mul_div_assoc, inv_mul_cancel₀ s.a_pos.ne',one_div] at m
      exact (inv_inv s.b).symm.trans_le (inv_anti₀ (by assumption) m)
    · rfl
  rw [recip, ite_eq_left (by trop),Slot.fcut,max_eq_left h]
  congr 1
  cash [s.a_pos]

theorem On.recip_stop (p : P.On s.a s.b) : P.recip s.a⁻¹ = 0 := by
  rw [recip, ite_eq_left (by trop), inv_inv, p.left]

theorem On.recip_comp (p : P.On s.a s.b) {x y} (h : x ≤ y) :
    (P.recip y).comp (P.recip x) = P.recip y := by
  by_cases hx : 0 < x
  · rw [recip, recip, ite_eq_left hx, ite_eq_left (hx.trans_le h), p.comp,
        min_eq_left (inv_anti₀ hx h)]
  unfold recip; rw [ite_eq_right hx, Hom.comp_id]

theorem On.recip_anti (p : P.On s.a s.b) (U : V.Sub) :
    Antitone (fun x => ((P.recip x).image U).dim) := by
  intro x y h
  dsimp only
  rw [←p.recip_comp h, Hom.image_comp]
  exact Hom.dim_image_le ..

open RateGrid

theorem On.hl_recip (p : P.On s.a s.b) (w : s.InRange G) (U) :
    P.hl s U = G.res s.a⁻¹ * avg G
      (fun i => ((P.recip (s.a⁻¹ * l i)).image U).dim) := by
  rw [hl,w.hrate]
  simp only [p.recip_fcut]

theorem On.hl_rebase (p : P.On s.a s.b) (q : P.On t.a t.b)
    {g : Scale} (ws : s.Warm g G) (wt : t.Warm g G)
    {U} (m : g.Mod (Obj.Sub.dim U)) :
    (P.hl s U).val =ₐ[g.v] (P.hl t U).val := by
  rw [p.hl_recip ws.inRange, q.hl_recip wt.inRange]
  have lp : Legal P := p.legal
  apply left_eq_left (fun x => ((P.recip x).image U).dim) ws.2
    (by trop) (by trop) (by trop) (by trop) (p.recip_anti U) (fun _ => Obj.Sub.dim_nonneg _)
  · simp [p.recip_stop]; apply bot_unique; rw [Hom.image_le]; intro i x _; simp
  · simp [q.recip_stop]; apply bot_unique; rw [Hom.image_le]; intro i x _; simp
  · rtrop [Hom.dim_image_le (P.recip 0) U, Obj.Sub.dim_nonneg ((P.recip 0).image U)]

open scoped Tally in
theorem On.hl_injection {W : C.Obj} {Q : RadialView W}
    (p : P.On s.a s.b) (q : Q.On s.a s.b)
    {f : V ⟶ₕ W} (inj : f.Injective)
    (comm : ∀ x, f.comp (P x) = (Q x).comp f) (U) :
    Q.hl s (f.image U) = P.hl s U := by
  have lp : Legal P := p.legal; have lq : Legal Q := q.legal
  unfold hl
  focus_sum
  intro
  rw [←Hom.image_comp, ←comm, Hom.image_comp, inj.dim_image]

end RadialView
end OAI.NumberTheory.RankCircuits.Square
