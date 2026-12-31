module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Spokes
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-!
# Short day wheels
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

variable {σ : Type} {L : Daylot σ} {z : x.Floatwheel p m L}

theorem calibrated [Forge.DialLaw] [Finite σ] (v : z.Ready U F) :
    z.ruler.Calibrated (x.edict m U F) (L.stencil F) := by
  rw [← stencil_spokes (x := x) (U := U) (m := m)]
  exact Forge.DialLaw.calibrated v h.basic

theorem wheel (inc : L.Ok F s)
    (r : ∀ a, (x.spokes p m L a).Ready (m.station U F) (.any _)
      (fun i => (x i).rolesTest) (z a))
    (one : ∀ a, ∀ᶠ i in U.f, OneCar (z a i).foot)
    (dj : Pairwise fun a b => ∀ᶠ i in U.f, Disjoint (z a i).foot (z b i).foot) :
    z.Ready U F := by
  refine ⟨fun a => ⟨r a,?_,?_⟩,dj⟩
  · rw [spokes_eq inc]
    exact axis_axis (inc.sun a)
  · let E := (z a).foot
    let k := (z a).k
    change (x.spokes p m L a).Licensed _ _ E k
    rw [spokes_eq inc]
    exact h.sun (inc.sun a) (one a) _

theorem available [Countable σ] (inc : L.Ok F s) :
    ∃ z : x.Floatwheel p m L, z.Ready U F := by
  obtain ⟨P,plan,_⟩ := Forge.fresh_plan h.basic.toBasic Usage.empty
  obtain ⟨t,ht⟩ := Countable.exists_injective_nat σ
  refine ⟨_, Forge.ok_make (p := x.spokes p m L)
    (k := fun a => (x.spokes p m L a).maxRef P) plan ht ?_⟩
  intro a
  rw [spokes_eq inc]
  exact h.deploy (inc.sun a) plan (t a)
