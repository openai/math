module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Hiring
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Clearance
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Loads
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.CatClimb

/-!
# Backing in a primed era
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide Filter

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face}
variable {p : x.Buttons} {s : ℕ → ℕ}

lemma backed_ci (a : Primed U p s F m) : U.CI := by
  obtain ⟨_,g⟩ := a.age
  obtain ⟨_,t,_⟩ := g.decks.wellStocked.has_opening
  exact ⟨_,t⟩

variable [Serre.Available.{0}]
lemma loft {M : Machine I} [U.CI] (v : Viewer M) : Loft U v.lamp :=
  U.ranked_climb _

lemma backed_worth (a : Primed U p s F m) :
    ∃ vol, Worthy (m.station U F) (x.lamp m) vol :=
  let ⟨_,c,_⟩ := a.calories
  ⟨_,c.worthy⟩


variable [Crosswind] [Haul.Ready]

lemma backed_still (a : Primed U p s F m) :
    Still (m.station U F) (x.viewer m) :=
  let ⟨_,g⟩ := a.age
  ⟨floatsLoads _ _, g.aboard, (Haul.Ready.law g.aboard).horizontal, clearance _ _,
    fun h h' f => (Tape.neutral_iff_meal a.balance h h' f).mp⟩

variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {r : Recipe U (x.lamp m) Z} {wide : Qty → Prop}

lemma backed (a : Primed U p s F m)
    (h : Live (m.station U F) r wide)
    (white : ∀ {u}, wide u → F.White u) :
    Wage.Standing (m.station U F) (x.viewer m) (r.wage wide) := by
  have : (m.station U F).U.CI := backed_ci a
  obtain ⟨_,h,_⟩ := h
  have w := backed_worth a
  have l : Loft (m.station U F).U (x.lamp m) := loft (x.viewer m)
  exact ⟨inferInstance,h.seats l w white,h.even l w.choose_spec,backed_still a⟩

/-- Exact sprint → bountiful. Does not require a switch between pins. -/
lemma cashes (a : Primed U p s H m) (axis : Primed U p s F m) (sub : F ⊆ H)
    (h : Live (m.station U H) r wide)
    (white : ∀ {v}, wide v → H.White v)
    (add : ∀ {v u}, wide v → H.supports u → 0 ≤ u → wide (v+u))
    {post : Post (x.machine m)} (real : post.Real (m.station U H))
    (reserve : ∀ {l}, (m.station U H).Inked l → post.Reserves (m.station U H) l)
    (job : Wage.Tender (m.station U H) (x.viewer m) (r.wage wide) post (m.station U F)) :
    Recipe.Bountiful (m.station U H) (x.viewer m) r wide (m.station U F) :=
  (backed a h white).bounty real reserve ⟨rfl,rfl,sub⟩
    axis.age.choose_spec.decks.wellStocked
    (fun _ sun _ _ pose => ⟨add pose.1 (sun.supports.mono sub) sun.nonneg, (add_zero _).trans pose.2⟩)
    job

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
