module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock.Load
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Range
public import OAI.NumberTheory.Langlands.BatteryPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.WireSys.Loader.Charge
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# Jets around axis shift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}
  {s : Stock P H} {s' : Stock P' H}

/-- A port has been fitted with jets on both sides. -/
structure Orbit (x : Port P P') (m : ℝ) (H : C) where
  u : Stock P H
  v : Stock P' H
  L : S.sys.Loader S.sys H
  M : S'.sys.Loader S'.sys H
  law : u.Law m
  far : v.Law m
  here : u.Loaded L
  there : v.Loaded M
  link : u.Joins v x.j x.m
  along {X : C} (p : S.Cut X) : M.cut (x.j.cut p) = x.j.cut (L.cut p)

namespace Orbit

variable {x : Port P P'} (a : Orbit x m H)

theorem create (op : OpenShutter P) (op' : OpenShutter P')
    (l : s.Law m) (l' : s'.Law m) (h : s.Joins s' x.j x.m) :
    ∃ a : Orbit x m H, a.u = s := by
  obtain ⟨_,_,wh⟩ := op
  obtain ⟨_,_,wh'⟩ := op'
  obtain ⟨L,hL⟩ := l.exists_loaded wh
  obtain ⟨M,hM⟩ := l'.exists_loaded wh'
  refine ⟨⟨s,s',L,M,l,l',hL,hM,h,?_⟩,rfl⟩
  obtain ⟨b,e⟩ := h
  intro X p
  exact (negative_dense wh _).induction_on p
    (isClosed_eq (M.uniform.continuous.comp x.j.e.continuous)
      (x.j.e.continuous.comp L.uniform.continuous)) fun q => by
      have c := Stock.cross _ b l' (p := (negative P).incl q) q.2 (x.m.ciso X)
        (x.carries ((negative P).incl q)).symm
      rw [hM _ c.1, hL ((negative P).incl q) q.2, c.2, e]
      rfl

theorem arrow (f : S.A X Y) :
    a.M.arr (x.j.arr f) = x.j.arr (a.L.arr f) := by
  apply S'.gph_inj (tLeft H)
  rw [← a.M.graph, ← x.j.graph, a.along, a.L.graph,
    S'.gph_shift, S.gph_shift, ← x.j.graph]
  exact x.j.e.app_pre ..

theorem calm {j : S.Shift S'} (h : Calm P' j) (p : S.Cut X) :
    a.M.cut (j.cut p) = S'.sys.ten.lcyl H (j.cut p) := by
  rw [a.there _ (h p).asRat, a.far.clear _ (h p)]

variable {K : C} {R₂ : Arith} {P₂ : S'.Paint R₂} {y : Port P P₂} (b : Orbit y m K)

theorem still (h : Calm P₂ x.j) (f : S.A X Y) : a.M.Still b.M (x.j.arr f) := by
  unfold WireSys.Loader.Still
  rw [← x.j.graph, a.along, b.calm h]

theorem commute (r : Range x y) : a.M.Commute b.M := by
  obtain ⟨ι,z,g,c⟩ := r.span
  apply a.M.commute_of_generate b.M (fun i => (z i).e) g
  intro i X p
  change a.M.Braid b.M ((z i).cut p)
  rcases c i with h | h | ⟨h,g⟩
  · rw [h]
    exact (b.M.braid_lcyl a.M _ (b.calm r.west _) (by rw [a.along, b.calm r.west])).symm
  · rw [h]
    exact a.M.braid_lcyl b.M _ (a.calm r.east _) (by rw [b.along, a.calm r.east])
  · apply a.M.braid_lcyl b.M _ (a.calm h _)
    rw [b.calm g]
    unfold Shift.cut
    rw [← (z i).e.app_lcyl]
    exact a.calm h _

end Orbit

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
