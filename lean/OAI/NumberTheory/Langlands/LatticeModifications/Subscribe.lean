module

public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Restricts
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim

/-!
# Subscription to horizontal ledger transport

Our unary Sunset tables subscribe to Tilt (exchange and rotation)
and permit specializing chamber programs (assuming supplied).
Here the promise; proofs separately. Lane relation on calls may depend
on crossing, not only color.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab AG AG.Space
open FieldSetup Scope.Quake

namespace FieldSetup.QuakeShape

variable {a : S.QuakeShape} (b : a.Pivot)

theorem Pivot.srcWord :
    (a.profile false).word =
      b.pre.map a.step ++ a.step b.x :: a.step b.y :: b.post.map a.step := by
  change (a.order _).map _ = _
  rw [b.src, List.map_append]; rfl

theorem Pivot.dstWord :
    (a.profile true).word =
      b.pre.map a.step ++ a.step b.y :: a.step b.x :: b.post.map a.step := by
  change (a.order _).map _ = _
  rw [b.tgt, List.map_append]; rfl

variable (l : S.Scope p) [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Crossing p l.ground.k S.n S.Emb]

abbrev Pivot.back :
    Corr p l.ground.k (a.profile true).word (a.profile false).word :=
  Corr.cast b.dstWord.symm b.srcWord.symm (Corr.cross p l.ground.k _ _ _ _)

end FieldSetup.QuakeShape

variable {l : S.Scope p}

namespace FieldSetup.Scope.Quake

abbrev wheelDial (q : l.Quake) (h : q.SoundWave) (f : Face) (s : Schedule S.clock) :=
  q.dial h f (s.paint f)

abbrev bankDial (q : l.Quake) (h : q.SoundWave) (d : Bool)
    (f : Face) (s : Schedule S.clock) :=
  (q.bank d).wheelDial (h.bank d) f s

theorem Table.Worthy.restricts {q : l.Quake} {h : q.SoundWave}
    {A : Ordnance (q.form h)} {t : q.Table h A} {R : Legend.Patch l}
    (w : t.Worthy R) {f g : Face} (a c : Schedule S.clock)
    (hne : f.Nonempty) (br : q.Brackets f (a.paint f))
    (fg : f ⊆ g) (eq : ∀ i ∈ f, a.side i = c.side i ∧ a.color i = c.color i) :
    (t.book f (a.paint f)).Restricts (t.book g (c.paint g)) (f.extendTo g) where
  nonneg := rxExtend_nonneg
  lit _ := rxExtend_lit fg
  active {X} hX := by
    have h : (t.book f (a.paint f)).ok X := by
      rw [w.ok f _ g (c.paint g)]
      exact hX.ok
    exact ⟨h, (w.casts hne br).healthy h⟩
  price _ x := w.price _ _ _ _ _ _ _ (ink_equal _ _ fg eq x)

end FieldSetup.Scope.Quake

namespace Sunset.Tables

variable {s : Sunset l}

structure Bank (f : Face) (t : Schedule S.clock)
    (g : Face) (u : Schedule S.clock) (d : Bool) : Prop where
  subset : f ⊆ g
  side (i) : i ∈ f → u.side i = d
  color (i) : i ∈ f → t.color i = u.color i

variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Crossing p l.ground.k S.n S.Emb]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k S.n S.Emb]
variable [WTProgram (l.roster Unit)]

variable (b : s.Tables)

def Exchanges : Prop :=
  ∀ (q : l.Quake) (h) (u : q.shape.Pivot)
      (f g v : Face) (a c t : Schedule S.clock),
    s.Fits q → q.Divided →
      Bank f a v t false → Bank g c v t true →
      (q.bankDial h false f a).Valid → (q.bankDial h true g c).Valid →
      q.Brackets v (t.paint v) →
        ∃ r : (s.ord _ (h.bank true)).Call → (s.ord q h).Call → Prop,
          (∀ x y, (Jog.cross false true).Rel x y →
            r ((b.table _ (h.bank true)).call x) ((b.table q h).call y)) ∧
          ∀ j e,
            WTProgram.Tilt (s.ord q h) (s.ord _ (h.bank true))
              (q.bankDial h false f a) (q.bankDial h true g c) () j e e
              ((b.table q h).book v (t.paint v))
              ⟨r, g.extendTo v, False⟩ (f.extendTo v) .wall
              (MarkCH.act _ (u.back l))

def Turns : Prop :=
  ∀ (q q' : l.Quake) (h h') (z : S.Leg)
      (f g : Face) (a c : Schedule S.clock),
    Rotate z q false q' false → s.Fits q → q.shape.Ordinary → q'.shape.Ordinary →
      g ⊆ f →
      (∀ i ∈ g, Jog.shift p z (a.color i) (c.color i)) →
      (q.wheelDial h f a).Valid → (q'.wheelDial h' g c).Valid →
        ∃ r : (s.ord q' h').Call → (s.ord q h).Call → Prop,
          (∀ x y, (Jog.ccw false false z).Rel x y →
            r ((b.table q' h').call x) ((b.table q h).call y)) ∧
          ∀ m, q.shape.order false = m ++ [z] →
            let u := m.map q.shape.step
            let v := [q.shape.step z]
            ∀ eu ev j e,
              WTProgram.Tilt (s.ord q h) (s.ord q' h')
                (q.wheelDial h f a) (q'.wheelDial h' g c) () j e e
                ((s.ord q h).alcove (q.wheelDial h f a))
                ⟨r, g.extendTo f, False⟩ .id (.scale ((p : ℚ)^wordDim v))
                (MarkCH.rotation _ u v eu ev).symm.toLinearMap

structure Subscribe (b : s.Tables) : Prop where
  wtReady (q : l.Quake) (h) : s.Fits q → q.Divided → (s.ord q h).WTReady
  exchange : b.Exchanges
  rotate : b.Turns

end Sunset.Tables
end OAI.NumberTheory.Langlands.LatticeModifications
