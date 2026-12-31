module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Sees

/-! Computing the action through parking -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Filter PIT
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
variable [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
variable {S : ActionA (F.V L m) A} {q : F.Prompt L m A} {c : q.Cue S}
variable (w : c.Plays)

variable {d : A}

def Fresh (q : F.Prompt L m A)
    (u : F.room.Region → IsoA (q.c.F (tUnit _)) (q.c.F d)) :=
  ∀ᶠ r in F.room.tails,
    q.c.vault.holds (F.base \ r) (u r).hom ∧ q.c.vault.holds (F.base \ r) (u r).inv

/-- Exactly the response of Jitter at the chosen charges. -/
structure Beacon (c : q.Cue S)
    (u : F.room.Region → IsoA (q.c.F (tUnit _)) (q.c.F d)) where
  wave : F.room.Region → ∀ X, IsoA (S X (tUnit _)) (S X d)
  natural {X Y} (f : Mor X Y) :
    ∀ᶠ r in F.room.tails,
      S.map f (aid _) ≫ₐ (wave r Y).hom = (wave r X).hom ≫ₐ S.map f (aid _)
  sees (x) : ∀ᶠ r in F.room.tails, c.Sees x (u r).hom (wave r _).hom

variable {u : F.room.Region → IsoA (q.c.F (tUnit _)) (q.c.F d)}

lemma beacon (t : c.Jitter) (h : Fresh q u) : Nonempty (Beacon c u) := by
  obtain ⟨z,n,s⟩ := t u h
  exact ⟨⟨z,n,s⟩⟩

namespace Beacon

variable (B : Beacon c u)

def pin (r : F.room.Region) (X) {a b : A} (v : IsoA (b ⊗ₒ d) a) :
    IsoA (S X b) (S X a) :=
  turn (B.wave r X) v

lemma intertwines {X Y} (f : Mor X Y) :
    ∀ᶠ r in F.room.tails, ∀ ⦃b a b' a'⦄ (v : IsoA (b ⊗ₒ d) a) (v' : IsoA (b' ⊗ₒ d) a')
      (g : Mor b b') (h : Mor a a'), (g ▷ₐ d) ≫ₐ v'.hom = v.hom ≫ₐ h →
        S.map f g ≫ₐ (B.pin r Y v').hom = (B.pin r X v).hom ≫ₐ S.map f h :=
  (B.natural f).mono fun _ w _ _ _ _ _ _ _ _ h => turn_natural w h

lemma on_actor (r X) {b a b' a'} (v : IsoA (b ⊗ₒ d) a) (v' : IsoA (b' ⊗ₒ d) a')
    (g : Mor b b') (h : Mor a a') (hg : (g ▷ₐ d) ≫ₐ v'.hom = v.hom ≫ₐ h) :
    S.map (aid X) g ≫ₐ (B.pin r X v').hom = (B.pin r X v).hom ≫ₐ S.map (aid X) h :=
  turn_natural (by simp) hg

include w in
lemma reflects (x) :
    ∀ᶠ r in F.room.tails, ∀ ⦃b a⦄ (v : IsoA (b ⊗ₒ d) a),
      c.Sees x
        ((q.c.active.addIso (u r) b).hom ≫ₐ q.c.F.map v.hom)
        (B.pin r _ v).hom :=
  (B.sees x).mono fun _ h _ _ v => sees_turn w h v

end Beacon

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
