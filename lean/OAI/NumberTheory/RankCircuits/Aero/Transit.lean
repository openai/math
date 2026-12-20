module

public import OAI.NumberTheory.RankCircuits.Aero.Convoy
public import OAI.NumberTheory.RankCircuits.Aero.Scope

/-! # Surveying a scope in transit -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    {p : Price W v} {t : ℝ} {w : Window p t T}
    {A : Type} [CommRing A] [Algebra K A]

open Chip

private abbrev pairLayout (a b : S) :=
  (Layout.atom a ℕ).prod (Layout.atom b ℕ)

private lemma few (a b : S) : (pairLayout a b).supp.Finite :=
  (((Set.finite_singleton _).subset (Layout.supp_atom ..)).union
    ((Set.finite_singleton _).subset (Layout.supp_atom ..))).subset (Layout.supp_prod ..)

lemma convoy_scope {l l' r r' m m' : Pair S}
    (h : w.Paths l.site r.site m.site) (h' : w.Paths l'.site r'.site m'.site)
    (hs : m.score = (1-t)*l.score + t*r.score)
    (hs' : m'.score = (1-t)*l'.score + t*r'.score)
    (z : A) :
    Convoy w (scope p l l' z) (scope p r r' z) (scope p m m' z) 0 := by
  let s : Lane w := ⟨_,_,_,h⟩
  let s' : Lane w := ⟨_,_,_,h'⟩
  let d (a b : Pair S) := scopeDev ⟨s,a.score⟩ ⟨s',b.score⟩ z
  have bd (j k : ℕ) :
      (d m m').w (j,k) ≤ (1-t)*(d l l').w (j,k) + t*(d r r').w (j,k) := by
    simp [d,hs,hs']; exact le_of_eq (by ring)
  let g : Truck w A :=
    ⟨_,_,few s s',(d l l').val,_,_,_,(d l l').isScore,(d r r').isScore,(d m m').isScore,fun _ => bd ..⟩
  refine ⟨g,scopeDev m m' z,few ..,?_,?_,rfl,?_⟩
  · exact congrArg (mint _) (dev_congr (by rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]))
  · exact congrArg (mint _) (dev_congr (by rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]))
  · rw [map_zero,add_zero]
    exact le_of_eq (congrArg (mint _) (dev_congr (by
      rw [Layout.map_prod,Layout.map_atom,Layout.map_atom,
        Layout.map_prod,Layout.map_atom,Layout.map_atom])))

lemma convoy_scope_refl (l r : Pair S) (z : A) :
    Convoy w (scope p l r z) (scope p l r z) (scope p l r z) 0 :=
  convoy_scope (w.paths_refl _) (w.paths_refl _) (by ring) (by ring) z

lemma convoy_stamp_refl {α B : Type} [Finite α] [Nonempty α] (l : S) (f : α → B) :
    Convoy w (stamp _ l f) (stamp _ l f) (stamp _ l f) 0 := by
  simpa using convoy_stamp (w:=w) ⟨_,_,_, w.paths_refl l⟩ f l
