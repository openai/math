module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Tracks

/-!
# Traces in a chosen palette sight
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (D : Depot K)
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {P P' : Type*} [Canvas P] [Canvas P'] [Preorder P] [Preorder P']
variable {a : S.Farm U P} {c : T.Farm V P'} {ρ : Face → Face}

/-- The visible sector enables passage between palettes in a zone. -/
structure Proud (x : Years K S) (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (a : S.Farm U P) (ρ : Face → Face) : Prop extends x.EraBy β p s a where
  sub {z} : a.pal z → ρ (shape z) ⊆ shape z
  ne {z} : a.pal z → (ρ (shape z)).Nonempty
  mono {z w} : a.pal z → a.pal w → z ≤ w → ρ (shape z) ⊆ ρ (shape w)
  slots {z w} : a.pal z → a.pal w → z ≤ w → (ρ (shape z)).slots = (ρ (shape w)).slots
  plus : D.Plus ∨ ∀ i j, ρ i = ρ j
  admit {d z m i j} : (a.zone β).Station d z m →
    (a.zone β).Active d z i → (a.zone β).Active d z j → i ≤ j →
    (D.Venue U x (ρ (shape j)) m).P.Admits (orth (ρ (shape i)))
      ((ρ (shape i)).route (ρ (shape j)))

variable {D}
namespace Proud

variable {d e : Deck U} {m n : S.Records} {z w i j : P}
variable (h : D.Proud x β p s a ρ)
include h

lemma covers (u : (a.zone β).Active d z i) : d.Covers (ρ (shape i)) :=
  fun _ t => (h.sub u.pal).trans (u.covers _ t)

lemma age (t : (a.zone β).Station d z m) (u : (a.zone β).Active d z i) :
    x.Age U p s d (ρ (shape i)) m :=
  (h.dawn t.pal).age (h.under t.toLayout) t.works (h.ne u.pal) (h.covers u)

lemma incl (t : (a.zone β).Inc d z m e w n)
    (u : (a.zone β).Active d z i) (v : (a.zone β).Active e w i) :
    x.Incl U p s (ρ (shape i)) m n 1 := by
  have ds := h.under t.src.toLayout
  have dm := ds.mono (h.shape_mono t.src.pal t.tgt.pal t.pal)
  have ok := h.up t.src.pal t.tgt.pal t.pal ds t.src.works
  exact ⟨(h.age t.src u).grown, (h.age t.tgt v).grown,
    ok.augments t.tgt.works t.tgt.valid le_rfl rfl t.deck t.agree one_pos
      (.of_factors ((h.dawn t.tgt.pal).flux dm.toUnder
        (h.under t.tgt.toLayout).toUnder t.deck))⟩

lemma gate (t : (a.zone β).Station d z m)
    (u : (a.zone β).Active d z i) (v : (a.zone β).Active d z j) (le : i ≤ j) :
    D.Gate U x p s (ρ (shape i)) (ρ (shape j)) m :=
  ⟨h.mono u.pal v.pal le, h.slots u.pal v.pal le,
    (h.age t u).grown, (h.age t v).grown, h.admit t u v le⟩

lemma tram [Theme.GrowLaw] (l : D.BasicLaw) :
    ((D.fleet U x).tram.see ρ).Valid (a.zone β) where
  valid := h.valid
  incl_comp i j u v w := l.base.incl_comp (h.incl i u v) (h.incl j v w)
  incl_iso i u v := l.base.incl_iso (h.incl i u v) (h.age i.src u) (h.age i.tgt v) i.deck
  enter_comp t u v w a b := l.base.enter_comp (h.gate t u v a)
    (h.gate t v w b) (h.gate t u w (a.trans b))
  enter_iso {d z m i j} t u v le := by
    rcases h.plus with k|k
    · exact k.enter_iso (h.gate t u v le) (h.age t u) (h.age t v)
    · change IsIso (D.enter U x (ρ (shape i)) (ρ (shape j)) m)
      rw [k (shape j) (shape i), l.base.enter_id (h.age t u).grown]
      infer_instance
  comm i u v r s le := l.base.comm (h.gate i.src u v le) (h.gate i.tgt r s le)
    (h.incl i u r) (h.incl i v s)

end Proud

variable {A : S.Patch} {F g : Face}

lemma proudSector (D : Depot K) (h : x.Sunrise β p s A F) (ng : g.Nonempty) :
    D.Proud x β p s (A.sector U g F) (fun _ => g) where
  toEraBy := h.sector ng
  sub z := z.1
  ne _ := ng
  mono _ _ _ := le_rfl
  slots _ _ _ := rfl
  plus := .inr fun _ _ => rfl
  admit _ _ _ _ := by
    rw [Face.route_self]
    exact Lab.Chart.admits _ (Lab.Route.enters_id _)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
open Supply Travel
variable {I : Type} {U : UFrame I} {S : Theme I} {K : Ac.{0}} [Tensor K]

/-- A patch supporting walk at constant visibility. -/
structure Ground (x : Years K S) (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (g F : Face) : Prop extends x.Sunrise β p s A F where
  ne : g.Nonempty
  sub : g ⊆ F

variable {x : Years K S} {β : TempoBand U} {p : x.Buttons} {s : ℕ → ℕ}
  {A : S.Patch} {g F : Face} {i : S.Pad U}

namespace Ground
variable (h : x.Ground β p s A g F)
include h

lemma era : x.EraBy β p s (A.sector U g F) := h.sector h.ne

lemma grown (hi : A.Fits β g F i) : x.Grown U p s g i.data :=
  ((h.era.dawn hi.pal).age (h.era.under hi.toLayout) hi.works h.ne
    (fun _ b => hi.pal.1.trans (hi.active.covers _ b))).grown

variable [Serre.Available.{0}]

lemma proud (D : Depot K) :
    D.Proud x β p s (A.sector U g F) (fun _ => g) :=
  D.proudSector h.toSunrise h.ne

lemma tracks [Theme.GrowLaw] {D : Depot K} (l : D.BasicLaw) :
    D.Tracks x β A g F :=
  ⟨(h.proud D).tram l⟩

end Ground
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
