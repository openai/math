module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit

/-! Limits of pages as the request grows. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page

open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {E : Ledger S}
variable {a b : E.Page} {d e : ℝ} {w u : NNReal} {X Y : C}

structure Limit (f : ℕ → ℝ) (y : ℕ → E.Page) (d : ℝ) (a : E.Page) : Prop where
  le n : f n ≤ d
  date : Tendsto f atTop (𝓝 d)
  K {w : NNReal} (hw : d ≤ w) : Tendsto (fun n => (y n).K w) atTop (𝓝 (a.K w))
  jet {w : NNReal} (hw : d ≤ w) {X} (x : S.pred X) :
    Tendsto (fun n => (y n).jet w x) atTop (𝓝 (a.jet w x))

namespace Limit

attribute [local instance] RankMetric.topologicalLattice RankMetric.orderClosedTopology

variable {f : ℕ → ℝ} {y : ℕ → E.Page} (h : Limit f y d a)
include h

theorem den (hw : d ≤ w) (X) :
    Tendsto (fun n => (y n).den w X) atTop (𝓝 (a.den w X)) :=
  ((S.continuous_lcyl X).tendsto _).comp (h.K hw)

omit h in
private theorem via {Z : Type*} [TopologicalSpace Z] [T2Space Z] {a b : Z} {g k : ℕ → Z}
    (ha : Tendsto g atTop (𝓝 a)) (hb : Tendsto k atTop (𝓝 b))
    (eq : ∀ n, g n = k n) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq ha hb (Eventually.of_forall eq)

theorem holds (g : ∀ n, (y n).Holds (f n)) : a.Holds d where
  toOK := (g 0).toOK
  nonneg := (g 0).nonneg.trans (h.le 0)
  rk_K hw := via ((continuous_rk.tendsto _).comp (h.K hw))
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub h.date))
    fun n => (g n).rk_K ((h.le n).trans hw)
  bot hw X := via (h.jet hw _) (h.den hw X) fun n => (g n).bot ((h.le n).trans hw) X
  rank hw X x := via ((continuous_rk.tendsto _).comp (h.jet hw x))
    (((tendsto_const_nhds.mul h.date).mul tendsto_const_nhds).add
      ((continuous_rk.tendsto _).comp (h.den hw X)))
    fun n => (g n).rank ((h.le n).trans hw) x
  inc hw _ _ _ _ _ he := le_of_tendsto_of_tendsto'
    (((S.continuous_map _).tendsto _).comp (h.jet hw _)) (h.jet hw _)
    fun n => (g n).inc ((h.le n).trans hw) _ he
  lcyl hw Y _ x := via (((S.continuous_map _).tendsto _).comp (h.jet hw _))
    (((S.continuous_lcyl Y).tendsto _).comp (h.jet hw x))
    fun n => (g n).lcyl ((h.le n).trans hw) Y x
  carry hw hu _ hp _ x := le_of_tendsto_of_tendsto'
    (((S.continuous_map _).tendsto _).comp (h.jet hw x)) (h.jet (hw.trans hu) x)
    fun n => (g n).carry ((h.le n).trans hw) hu hp x
  sections_le hw _ x := ge_of_tendsto' (h.jet hw x)
    fun n => (g n).sections_le ((h.le n).trans hw) x
  generated := fun _ hw X x _ hx hk => via (h.jet hw x)
    (tendsto_const_nhds.sup_nhds (h.den hw X))
    fun n => (g n).generated ((h.le n).trans hw) hx ((h.le n).trans hk)

theorem clear (g : ∀ n, (y n).Clear (f n))
    (hc : ∀ X, IsClosed {x : S.pred X | E.H.mem x}) :
    a.Clear d :=
  fun _ hw => ⟨(hc _).mem_of_tendsto (h.K hw)
    (Eventually.of_forall fun n => (g n ((h.le n).trans hw)).1),
    fun x => (hc _).mem_of_tendsto (h.jet hw x)
      (Eventually.of_forall fun n => (g n ((h.le n).trans hw)).2 x)⟩

theorem travels {p} (g : ∀ n, (y n).Travels (f n) id p) :
    a.Travels d id p := fun _ _ hw hu _ x =>
  via (((S.continuous_pre _).tendsto _).comp (h.jet (hw.trans hu) x))
    (h.jet hw x) fun n => g n ((h.le n).trans hw) hu x

end Limit
end OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page
