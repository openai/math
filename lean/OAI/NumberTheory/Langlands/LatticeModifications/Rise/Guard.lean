module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet

/-! Connecting a rise to selected slots of a venue. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Rise

variable {l : S.Scope p} {I : Type}

@[ext]
structure Guard (g : Rise l I) (y : ℕ → S.QuakeShape) (Z : Finset ℕ) where
  index : I ≃ Z
  eq (i : I) : g.y i = y (index i)

namespace Guard

variable {g : Rise l I} {y : ℕ → S.QuakeShape} {Z Z' : Finset ℕ}
  (G : g.Guard y Z)

abbrev slot (i : I) : ℕ := G.index i

section refl

variable (E : I ≃ Z)

def NeutralAt (l : S.Scope p) (y : ℕ → S.QuakeShape) (E : I ≃ Z) : Prop :=
  ∀ i d, Neutral l.perm ((y (E i)).profile d).word

abbrev via (h : NeutralAt l y E) : Rise l I :=
  ⟨fun i => y (E i), h⟩

abbrev refl (h : NeutralAt l y E) : (via E h).Guard y Z :=
  ⟨E, fun _ => rfl⟩

end refl

/-- Reduce all dependency to the case `g.y = fun i ↦ y (E i)`. -/
@[elab_as_elim]
def casesRefl {motive : (g : Rise l I) → g.Guard y Z → Sort*} {g : Rise l I}
    (G : g.Guard y Z) (refl : ∀ E h, motive _ (refl E h)) : motive g G := by
  obtain ⟨y', n⟩ := g
  obtain ⟨E, e⟩ := G
  have eq : y' = _ := funext e
  subst y'
  exact refl E n

def tags (v : Venue l y) : g.Tags := fun i => v.tag (G.slot i)

theorem quake (v : Venue l y) (i : I) : g.quake (G.tags v) i = v.quake (G.slot i) := by
  induction G using casesRefl
  exact rfl

theorem mem (i : I) : G.slot i ∈ Z := (G.index i).2

def sites {v : Venue l y} (h : Z ⊆ Z') (a : v.Pose Z') : g.Sites (G.tags v) :=
  fun i => (G.quake v i).symm ▸ a.pair ⟨_, h (G.mem i)⟩

abbrev viewAt (s : I → Bool) : Viewlet l y I :=
  ⟨G.slot, s, by intro i; rw [← G.eq]; exact g.neutral _ _⟩

abbrev view := G.viewAt g.base

theorem viewsAt (s) : (G.viewAt s).Views Z where
  mem := G.mem
  surj k := ⟨_, congrArg Subtype.val (G.index.apply_symm_apply k)⟩
  inj := Subtype.val_injective.comp G.index.injective

theorem views : G.view.Views Z := G.viewsAt _

theorem index_viewsAt (s) : (G.viewsAt s).index = G.index := Equiv.ext fun _ => rfl

variable [Fintype I] [DecidableEq I]

theorem seesAt (s) (v : Venue l y) : (G.viewAt s).Sees v (g.scene s (G.tags v)) := by
  induction G using casesRefl
  exact .refl

theorem sees (v : Venue l y) : G.view.Sees v (g.scene g.base (G.tags v)) :=
  G.seesAt ..

variable {v : Venue l y}

theorem strings_sites (s) (h : Z ⊆ Z') (a : v.Pose Z') :
    Rise.strings s (G.sites h a) =
      (G.seesAt s v).strings (fun i => h (G.mem i)) a := by
  induction G using casesRefl
  exact rfl

theorem label_sites (h : Z ⊆ Z') (a : v.Pose Z') :
    label (G.sites h a) = G.view.label (fun i => h (G.mem i)) a := by
  induction G using casesRefl
  exact rfl

end Guard
end Rise
end OAI.NumberTheory.Langlands.LatticeModifications
