module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Link
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp

/-!
# Simultaneous principalizations
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG

variable {G : Ground}

open Job Space QIdeal

variable {X : Job G}

/-- Finite type ideal whose vanishing locus is supported on the
special fibre. -/
structure Weed (X : Job G) (I : QIdeal X.space) : Prop where
  fg : I.FG
  good : X.nz ⊆ I.good

lemma Weed.pull {I} (h : Weed X I) (Y : X.Lift) :
    Weed Y.job (I.pull Y.map) := by
  refine ⟨h.fg.pull _, ?_⟩
  rw [Y.nz, QIdeal.good_pull]
  exact Set.preimage_mono h.good

structure Rakes (t : Set (QIdeal X.space)) (Y : X.Lift) : Prop where
  noble : Y.Noble
  principal : ∀ I ∈ t, (I.pull Y.map).Principal
  lift {W : Job G} (hw : W.Clean) {f} (ha : W.param.Away X.param f)
    (h : ∀ I ∈ t, (I.pull f).Principal) :
    ∃ g, g ≫ Y.map = f

class RakeAPI (G : Ground) : Prop where
  one {X : Job G} : X.Clean → ∀ ⦃I⦄, Weed X I →
    ∃ Y, Rakes {I} Y ∧
      ∃ D : Stamp Y.space, D.ideal = I.pull Y.map ∧ RelAmple Y.map D.L

namespace Rakes

variable {t : Set (QIdeal X.space)} {Y : X.Lift}

lemma raises (h : Rakes t Y) {L : Link X} (f : L.Fine)
    (e : ∀ I ∈ t, I.pull L.src = I.pull L.dst) : L.Raises Y := by
  intro W w m a i he
  apply h.lift w (a.comp f.away)
  intro I hi
  rw [pull_comp, ← e I hi, ← pull_comp, he, pull_comp]
  exact (h.principal I hi).pull _

lemma many [LiftAPI G] [RakeAPI G] (x : X.Clean)
    (ht : t.Finite) (h : ∀ I ∈ t, Weed X I) : ∃ Y, Rakes t Y := by
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    refine ⟨_, x.root, by simp, ?_⟩
    intro W w f a p
    exact ⟨f, rfl⟩
  | @insert I t _ _ ih =>
    obtain ⟨Y, y⟩ := ih fun J hj => h J (.inr hj)
    obtain ⟨Z, z, -⟩ := RakeAPI.one y.noble.toClean ((h I (.inl rfl)).pull Y)
    refine ⟨_, y.noble.trans x z.noble, ?_, ?_⟩
    · rintro J (rfl|hj)
      · exact z.principal _ rfl
      · exact (y.principal J hj).pull Z.map
    intro W w f a p
    obtain ⟨g, rfl⟩ := y.lift w a fun J hj => p J (.inr hj)
    obtain ⟨k, rfl⟩ := z.lift w (f := g) (fun _ _ => a _) (by
      rintro _ rfl
      exact p I (.inl rfl))
    exact ⟨k, rfl⟩

end Rakes

lemma Control.principalize [LiftAPI G] [RakeAPI G]
    {test ok} (c : Control (X := X) test ok)
    (x : X.Clean) (f : ∀ L, test L → L.Fine) :
    ∃ s : Set (Link X), s.Finite ∧ (∀ L ∈ s, test L) ∧
      ∀ ⦃t : Set (QIdeal X.space)⦄, t.Finite → (∀ I ∈ t, Weed X I) →
        (∀ L ∈ s, ∀ I ∈ t, I.pull L.src = I.pull L.dst) →
        ∃ Y, Rakes t Y ∧ ok Y := by
  obtain ⟨s, hs, ht, ho⟩ := c
  refine ⟨s, hs, ht, ?_⟩
  intro t ft w e
  obtain ⟨Y, y⟩ := Rakes.many x ft w
  exact ⟨Y, y, ho y.noble fun L h => y.raises (f L (ht L h)) (e L h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
