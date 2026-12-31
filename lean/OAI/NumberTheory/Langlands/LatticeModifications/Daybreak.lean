module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSector
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule

/-!
# Arithmetic side of Bare readiness

A dawn at a patch enables sector walking and dispatch.
An era for a farm enables palette travel when entry criteria are also met.

The assumption about factors is easiest to source by using patches
consistently driven by fuel regulation.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Travel Filter

variable {I : Type} {S : Theme I}

namespace Theme.Patch
variable {U : UFrame I}

/-- Factor equality on common inventory. -/
def Flux (A : S.Patch) (U : UFrame I) (F : Face) : Prop :=
  ∀ {d e : Deck U}, d.Under F → e.Under F → d ⊆ e →
  ∀ᶠ i in U.f, ∀ t ∈ (d.tray i).kit.tokens,
    (A.scale i (d.tray i)).factor t = (A.scale i (e.tray i)).factor t

lemma Fueled.flux {A : S.Patch} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {s : I → Schedule c} {q : Fuel} (h : A.Fueled U q s) (F : Face) :
    A.Flux U F :=
  fun _ ve => h.mono ve.valid

/-- Forward transport along comparable shapes. -/
def Up (A B : S.Patch) (U : UFrame I) (F : Face) : Prop :=
  ∀ {d : Deck U}, d.Under F → ∀ {m}, A.OK d m → B.OK d m

end Theme.Patch

namespace Emission.Years

variable {K : Ac.{0}} [Tensor K] (x : Years K S)
variable (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ)

structure Dawn (A : S.Patch) (F : Face) : Prop where
  nonempty : F.Nonempty
  flux : A.Flux U F
  can {d : Deck U} : d.Under F → Agenda.Can A.agenda d
  age {d : Deck U} : d.Under F → ∀ {m}, A.OK d m →
    ∀ {g : Face}, g.Nonempty → d.Covers g → x.Age U p s d g m

variable {P : Type*} [Canvas P] [Preorder P]

structure Era (a : S.Farm U P) : Prop where
  dawn {z} : a.pal z → x.Dawn U p s (a.patch z) (shape z)
  shape_mono {z w} : a.pal z → a.pal w → z ≤ w → shape z ⊆ shape w
  up {z w} : a.pal z → a.pal w → z ≤ w → (a.patch z).Up (a.patch w) U (shape z)
  joined : a.realm.Joined

variable {x U p s} {A : S.Patch} {F : Face} {a : S.Farm U P}

lemma Dawn.sub (h : x.Dawn U p s A F)
    {G : Face} (le : G ⊆ F) (ne : G.Nonempty) : x.Dawn U p s A G where
  nonempty := ne
  flux d e := h.flux (d.mono le) (e.mono le)
  can d := h.can (d.mono le)
  age d := h.age (d.mono le)

lemma Dawn.sector (h : x.Dawn U p s A F) {g : Face} (ng : g.Nonempty) :
    x.Era U p s (A.sector U g F) where
  dawn b := h.sub b.2 (ng.mono b.1)
  shape_mono _ _ le := le
  up _ _ _ := by intro d _ m t; exact t
  joined s n e := by
    obtain ⟨z,m⟩ := n
    exact ⟨g,id, ⟨le_rfl,(e z m).1.trans (e z m).2⟩,
      fun _ hm => ⟨e _ hm, le_rfl, (e _ hm).1⟩, monotone_id.monotoneOn _⟩

lemma Era.under (h : x.Era U p s a) {d z} (l : a.realm.Layout d z) :
    d.Under (shape z) where
  valid := l.valid
  nonempty := l.top.imp fun _ t => t.1
  shape _ m := by
    obtain ⟨b,p,_,e⟩ := l.small _ m
    rw [← e]
    exact (h.dawn p).nonempty
  sub _ m := by
    obtain ⟨b,p,s,e⟩ := l.small _ m
    rw [← e]
    exact h.shape_mono p l.pal s

lemma Era.ready (h : x.Era U p s a) : a.Ready where
  joined := h.joined
  shape_mono := h.shape_mono
  can l := (h.dawn l.pal).can (h.under l)
  prior l q s := (h.up l.pal q s (h.under l.toLayout) l.works).toOK

end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
