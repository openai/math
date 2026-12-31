module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Jitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-! Through the actor -/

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

include w

private lemma mono (x p h) : (q.row x p h).Monic := by
  obtain ⟨r,hr⟩ := w.liner.split x p h
  have k : (q.l.row x p h).Monic :=
    Mor.cancelRight_iff.mp fun _ _ _ he => by
      simpa [Mor.seq_assoc,hr] using congrArg (· ≫ₐ r) he
  exact (IsoA.hom_isIso _).monic.seq (k.seq (IsoA.hom_isIso _).monic)

lemma mono_grow (x p h a) : (c.grow x p h a).Monic := by
  have k := (w.good.scales a).exact.map_monic (mono w x p h)
  exact (IsoA.inv_isIso _).monic.seq (k.seq (IsoA.hom_isIso _).monic)

lemma unique {n} (v : F.studio.Valid L n) {x a b} {f : Mor (q.c.F a) (q.c.F b)} {g g'}
    (r : c.Sees x f g) (s : c.Sees x f g') : g = g' := by
  have h : ∀ᶠ p in F.studio.test.high, F.roll.live x p := v.tail x
  exact w.detect _ _ (h.mono fun p hp =>
    (mono_grow w x p hp b).cancel.mp ((r p hp).trans (s p hp).symm))

private lemma tile_iff {x a b} {f : Mor (q.c.F a) (q.c.F b)} {g} :
    c.Sees x f g ↔ ∀ p h, Tile (c.mod p) q.c.zip (q.row x p h) g f := by
  simp only [Tile,w.good.active]
  rfl

lemma sees_turn {x d}
    {i : IsoA (S (F.X L m x) (tUnit _)) (S (F.X L m x) d)}
    {u : IsoA (q.c.F (tUnit _)) (q.c.F d)} (r : c.Sees x u.hom i.hom)
    {b a : A} (v : IsoA (b ⊗ₒ d) a) :
    c.Sees x ((q.c.active.addIso u b).hom ≫ₐ q.c.F.map v.hom) (turn i v).hom := by
  rw [tile_iff w] at r ⊢
  rw [← w.good.active]
  exact fun p h => (r p h).turns v


lemma sees_whisker {x a b} {f : Mor (q.c.F a) (q.c.F b)}
    {i : IsoA (S (F.X L m x) a) (S (F.X L m x) b)}
    (h : c.Sees x f i.hom) (d : A) :
    c.Sees x (q.c.active.wr f d) (shear i d).hom := by
  rw [tile_iff w] at h ⊢
  rw [← w.good.active]
  exact fun p h' => (h p h').whisker d

omit w

lemma sees_seq {x a b d} {f : Mor (q.c.F a) (q.c.F b)}
    {g : Mor (q.c.F b) (q.c.F d)} {i j}
    (h : c.Sees x f i) (k : c.Sees x g j) :
    c.Sees x (f ≫ₐ g) (i ≫ₐ j) := by
  intro p l
  rw [q.c.active.wl_seq,AF.map_seq,Mor.seq_assoc,k,raₐ% h]

lemma sees_inv {x a b} {f : IsoA (q.c.F a) (q.c.F b)}
    {i : IsoA (S (F.X L m x) a) (S (F.X L m x) b)}
    (h : c.Sees x f.hom i.hom) :
    c.Sees x f.inv i.inv := by
  intro p l
  apply ((q.Γ p).map_isIso i.hom_isIso).cancel_left.mp
  rw [← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq,raₐ% h,
    ← q.c.active.wl_seq,IsoA.hom_inv,q.c.active.wl_aid,Mor.seq_aid]


end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
