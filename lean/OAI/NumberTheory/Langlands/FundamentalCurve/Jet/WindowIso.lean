module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.Mor.TorsionGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Specialized quotient isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

namespace WindowIso

variable {R : Arith} {A B : R.Bundle} {f : Mor A.obj B.obj}
variable {X : A.Cut} {Y : B.Cut} {v : R.Place} {s : Specialization v} [s.Good]

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → A.Cut} {y : ι → B.Cut}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (h : ∀ i, WindowIso s A B f (x i) (y i)) :
    WindowIso s A B f X Y :=
  fun a b => (Mor.gapT _).quotIso_limit
    ((s.continuous_sp a b A).continuousAt.tendsto.comp hx)
    ((s.continuous_sp a b B).continuousAt.tendsto.comp hy)
    (fun i => h i a b)

theorem of_range (h : (A.map B f).QuotIso X Y)
    (hr : ∀ a b, ((v.reduce a b).map f).range ⊔ s.sp a b B Y = ⊤) :
    WindowIso s A B f X Y := by
  intro a b
  refine (Mor.gapT _).quotIso (s.push_sp_le a b A B f
    (Mor.push_le_iff.mpr h.pull.ge)) (hr a b) ?_
  rw [← s.sp_top a b A, ← s.sp_top a b B,
    s.rk_sp, s.rk_sp, s.rk_sp, s.rk_sp, ← mul_sub, ← mul_sub,
    h.rk_top_sub (Mor.gap_gc _)]

theorem top (hx : X = ⊤) (hy : Y = ⊤) : WindowIso s A B f X Y := by
  intro a b
  rw [hx, hy, s.sp_top, s.sp_top]
  exact ⟨Mor.pull_top _, sup_top_eq _⟩

variable (s)

theorem of_red (h : A.QIso B f X Y)
    (hr : ∀ a b, (v.reduce a b).sub (f.range ⊔ B.sat Y) = ⊤) :
    WindowIso s A B f X Y := by
  refine of_range ⟨h.pull, h.range⟩ fun a b => ?_
  rw [s.sp_of_sat a b h.tgt, ← (v.reduce_rightExact a b).sub_range,
    ← (v.reduce_rightExact a b).sub_sup, hr]

theorem of_full (h : A.QIso B f X Y)
    (hr : f.range ⊔ B.sat Y = ⊤) : WindowIso s A B f X Y :=
  of_red s h (by intro a b; rw [hr, AF.sub_top])

theorem of_loss [Bundle.HaveQLoss R] [TotalKit R] (h : A.QIso B f X Y)
    {w : R.Place} (hw : B.LossAt w f Y) (hv : v.Coprime w) :
    WindowIso s A B f X Y := by
  apply of_red s h
  intro a b
  have := h.torsion
  have e := TotalKit.deg_reduce_le v a b (B.qLoss f Y)
  rw [h.disjoint hw hv] at e
  have z : IsZeroA (v.reduce a b (f.range ⊔ B.sat Y).quot) :=
    R.deg_eq_zero.mp (e.antisymm (R.deg_nonneg _))
  rw [(v.reduce_rightExact a b).sub_eq_ker_proj, z.eq_to ((v.reduce a b).map _), Mor.ker_zero]

end WindowIso
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
