module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.SiestaFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture

/-!
# Factory footing on a single car
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d : Deck U} {F : Face} {m : T.Records}
namespace ShortDay
variable (h : x.ShortDay U p s d F m)
include h

omit h in
lemma oneCar (p : Blueprint) (F : Face) (l : Lane) (j : ℕ) :
    OneCar (p.reserve F l j) := by
  classical
  refine ⟨l.name,fun t ht => ?_⟩
  rcases Finset.mem_union.mp ht with ht|ht
  all_goals rw [Lane.cell_addr (Finset.mem_filter.mp ht).1]; rfl

theorem deploy {w} (ray : F.Sunray w)
    {P : I → LoomPlan}
    (plan : LoomPlan.Sound P (m.station U F) (x.edict m U F).roles)
    (t : ℕ) :
    let q := x.axis p s m w
    q.Deploy w.path (x.edict m U F) (q.pack P t F (.any _) (q.maxRef P)) := by
  refine ⟨?_,axis_axis ray,h.sun ray (.of_forall fun _ => oneCar ..) _⟩
  refine Forge.ready_pack plan ray.supports ray.nonneg (Forge.grows_max plan _) ?_ ?_
  · exact .of_forall fun _ => le_rfl
  · exact h.stocks.axis_stock _ h.sound F w _ _

theorem renewal [Forge.WheelLaw] : (x.edict m U F).GridRenew (F.light s) := by
  intro z hz r hr W u
  obtain ⟨w,ray,lab⟩ := h.ray hz
  obtain ⟨P,plan,disj⟩ := Forge.fresh_plan h.basic.toBasic (W := W)
    {u with roles := .of_forall fun _ _ _ => trivial}
  have dep := h.deploy ray plan 0
  refine ⟨_,_,_,ray.le s,lab,dep.axis.gridFee,
    Forge.WheelLaw.spoke h.basic dep (hr.mono fun _ a => a.1), ?_⟩
  filter_upwards [disj,dep.toReady.whole] with i hd sub
  exact (hd _ _).mono_right sub
