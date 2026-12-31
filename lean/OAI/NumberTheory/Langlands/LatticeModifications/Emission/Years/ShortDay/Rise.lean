module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Spokes
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird

/-!
# One-car launches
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

theorem rise : (x.edict m U F).Rise := by
  intro z hz r b many _ A ha y ny
  obtain ⟨w,ray,lab⟩ := h.ray hz
  obtain ⟨q,ok,dj,bf,_⟩ := Forge.launch_of_footprint
    (p := x.axis p s m w) (good := fun _ => True)
    h.basic b (axis_axis ray) (fun _ e => by cases e) (fun e => (e rfl).elim) (by
      intro P E _
      apply Forge.Affordable.of_one
      refine ⟨h.stocks.axis_stock _ h.sound F w _ _,?_⟩
      intro q slice
      exact ⟨h.sun ray (.of_forall fun _ => oneCar ..) _ _ one_pos _ slice,trivial⟩) many ha ny
  exact ⟨_,ok,dj,bf,lab,trivial⟩
