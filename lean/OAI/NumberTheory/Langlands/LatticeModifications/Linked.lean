module

public import OAI.NumberTheory.Langlands.LatticeModifications.Speeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Venue

/-!
# Literal links

Paper 4 `ct:patch`, common geometry across slots, tested on literal
representatives of a pose (so no relabeling in the definition).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace FieldSetup.Scope.Quake

/-- String contact, false side of an ordinary quake. -/
def Contact (q : l.Quake) (w : S.clock.Panel → ℝ) (t : ℝ)
    (x y : q.String false) : Prop :=
  Tags.String.Contact (Tags.depth p _) ((q.arr false).boxSpeed p w) t x y

lemma Contact.down {q : l.Quake} {w t u} {x y}
    (h : q.Contact w t x y) (le : u ≤ t)
    (n : S.clock.Native p (q.shape.order false) w) :
    q.Contact w u x y := by
  exact Tags.String.Contact.down h (fun _ _ e => Witt.Frame.ideal_anti <|
    div_le_div_of_nonneg_right e
      (Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)).le)
    ((q.arr false).boxSpeed_fast p.2.pos n).toNative le

variable {q q' : l.Quake}

/-- Contact and label offset. Different quakes allowed for convenience; requires
them _equal_, in which case simply `Contact` on the strings plus label offset. -/
def Pair.Link (x : q.Pair) (y : q'.Pair)
    (w : S.clock.Panel → ℝ) (t : ℝ) (g : Offset S.n F) : Prop :=
  y.label = (Offset.adel g)⁻¹ • x.label ∧
    ∃ e : q' = q, q.Contact w t (x.string false) (e ▸ y.string false)


lemma Pair.link_iff {x y : q.Pair} {w t g} :
    x.Link y w t g ↔ y.label = (Offset.adel g)⁻¹ • x.label ∧
      q.Contact w t (x.string false) (y.string false) :=
  and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

lemma Pair.Link.down {x : q.Pair} {y : q'.Pair} {w t u g}
    (h : x.Link y w t g) (le : u ≤ t)
    (n : S.clock.Native p (q.shape.order false) w) :
    x.Link y w u g := by
  obtain ⟨a, e, hc⟩ := h
  exact ⟨a, e, hc.down le n⟩

end FieldSetup.Scope.Quake

namespace Venue.Pose

variable {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

/-- Linked in a pose. Requires also `r,s` in the slots. -/
def Linked (P : v.Pose Z) (r s : ℕ) (w : S.clock.Panel → ℝ)
    (t : ℝ) (Ω : Set (Offset S.n F)) : Prop :=
  ∃ hr hs, ∃ g ∈ Ω, (P.pair ⟨r, hr⟩).Link (P.pair ⟨s, hs⟩) w t g

variable {P : v.Pose Z} {r s : ℕ} {w : S.clock.Panel → ℝ}
  {t u : ℝ} {Ω Ω' : Set (Offset S.n F)}

lemma linked_empty : ¬ P.Linked r s w t ∅ :=
  fun ⟨_, _, _, h, _⟩ => h

lemma Linked.mono (h : P.Linked r s w t Ω) (le : Ω ⊆ Ω') :
    P.Linked r s w t Ω' :=
  let ⟨hr, hs, g, hg, h⟩ := h
  ⟨hr, hs, g, le hg, h⟩

lemma linked_union :
    P.Linked r s w t (Ω ∪ Ω') ↔
      P.Linked r s w t Ω ∨ P.Linked r s w t Ω' := by
  refine ⟨?_, fun h => h.elim (·.mono Set.subset_union_left) (·.mono Set.subset_union_right)⟩
  rintro ⟨hr, hs, g, hg | hg, h⟩
  · exact Or.inl ⟨hr, hs, g, hg, h⟩
  · exact Or.inr ⟨hr, hs, g, hg, h⟩

lemma Linked.down (h : P.Linked r s w t Ω) (le : u ≤ t)
    (n : S.clock.Native p ((y r).order false) w) :
    P.Linked r s w u Ω :=
  let ⟨hr, hs, g, hg, h⟩ := h
  ⟨hr, hs, g, hg, h.down le n⟩

lemma linked_restrict {Z' : Finset ℕ} (sub : Z' ⊆ Z) (hr : r ∈ Z') (hs : s ∈ Z') :
    (P.restrict sub).Linked r s w t Ω ↔ P.Linked r s w t Ω :=
  ⟨fun ⟨_, _, h⟩ => ⟨sub hr, sub hs, h⟩, fun ⟨_, _, h⟩ => ⟨hr, hs, h⟩⟩

end Venue.Pose
end OAI.NumberTheory.Langlands.LatticeModifications
