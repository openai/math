module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.Hue

/-!
Point-receipts on two terrains: may also change venue off-face.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open FieldSetup Filter Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {y y' : ℕ → S.QuakeShape}
  {v : Venue l y} {v' : Venue l y'}

private def move {Z} (eq : ∀ j ∈ Z, v.quake j = v'.quake j) (P : v.Pose Z) :
    v'.Pose Z :=
  ⟨fun j => castPair (eq _ j.2) (P.pair j), P.offset⟩

private lemma songs_move {Z} (eq : ∀ j ∈ Z, v.quake j = v'.quake j)
    (P : v.Pose Z) (s : Schedule S.clock) (b : Badge) (hb : b.slot ∈ Z) :
    P.songs s b hb = (move eq P).songs s b hb := by
  have aux {q q' : l.Quake} (e : q = q') (x : q.Pair) :
      ((x.site (s.side b.col)).offset (P.offset b)).songs =
        (((castPair e x).site (s.side b.col)).offset (P.offset b)).songs := by
    cases e
    rfl
  dsimp [Venue.Pose.songs, Venue.Pose.site, move]
  exact congrFun (aux (eq _ hb) (P.pair ⟨_,hb⟩)) (s.color b.col)

private lemma paid_move {g : Rise l Unit} (s : Sprig g)
    {Z} (eq : ∀ j ∈ Z, v.quake j = v'.quake j)
    (P : v.Pose Z) (j : ℕ) (hj : j ∈ Z) (d : ℝ) :
    (∃ z ∈ s.bud (v.quake j), P.pair ⟨j,hj⟩ ∈ s.blot.spot z d) →
    ∃ z ∈ s.bud (v'.quake j), (move eq P).pair ⟨j,hj⟩ ∈ s.blot.spot z d := by
  have aux {q q' : l.Quake} (e : q = q') (x : q.Pair) :
      (∃ z ∈ s.bud q, x ∈ s.blot.spot z d) →
        ∃ z ∈ s.bud q', castPair e x ∈ s.blot.spot z d := by
    cases e
    exact id
  exact aux (eq j hj) _

section

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  (o : Outpost B) {l : S.Scope o.p} {v : Venue l y} {v' : Venue l y'}
  {g : Rise l Unit} (s : Sprig g) (j : ℕ)
  (X : Col → S.clock.Color) (a : Col → Bool)

private lemma rect_move {Z} (eq : ∀ j ∈ Z, v.quake j = v'.quake j)
    (P : v.Pose Z) (w : Sigils) :
    o.vox.rect ⟨X,a,v⟩ w P = o.vox.rect ⟨X,a,v'⟩ w (move eq P) := by
  refine o.vox.weave.tuck_congr _ _ _ (fun i _ => ?_)
  unfold Vox.signalCut
  dsimp [Terrain.sched]
  split
  · rw [songs_move eq P]
  · rfl

private lemma offers_move (w : Sigils) (d : ℝ)
    (eq : ∀ j ∈ w.forget.slots, v.quake j = v'.quake j) :
    (Terrain.waxRecord o ⟨X,a,v⟩ s.blot (s.bud (v.quake j)) w).offers d ⊆
    (Terrain.waxRecord o ⟨X,a,v'⟩ s.blot (s.bud (v'.quake j)) w).offers d := by
  rintro _ ⟨P,⟨⟨hj,h⟩,ok⟩,rfl⟩
  exact ⟨move eq P, ⟨⟨hj,paid_move s eq P j hj d h⟩,ok⟩, (rect_move o X a eq P w).symm⟩

private lemma wax_move (w : Sigils) (b : ℝ)
    (eq : ∀ j ∈ w.forget.slots, v.quake j = v'.quake j) :
    Terrain.wax o ⟨X,a,v⟩ s.blot (s.bud (v.quake j)) b w =
    Terrain.wax o ⟨X,a,v'⟩ s.blot (s.bud (v'.quake j)) b w := by
  unfold Terrain.wax
  have e : _ = _ := funext fun d => (offers_move o s j X a w d eq).antisymm
    (offers_move o s j X a w d (fun _ h => (eq _ h).symm))
  unfold Terrain.waxRecord at *
  dsimp only at e
  rw [e]
  rfl

theorem scent (t : Terrain l y) (t' : Terrain l y') (w : Sigils) (b : ℝ)
    (eq : ∀ j ∈ w.forget.slots, t.venue.quake j = t'.venue.quake j)
    (hx : ∀ c ∈ w.forget.face, t.colors c = t'.colors c)
    (hs : ∀ c ∈ w.forget.face, t.side c = t'.side c) :
    Terrain.wax o t s.blot (s.onYear t j) b w =
      Terrain.wax o t' s.blot (s.onYear t' j) b w :=
  (Terrain.wax_congr o t.venue hx hs s.blot (s.onYear t j) b).trans
    (wax_move o s j t'.colors t'.side w b eq)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
