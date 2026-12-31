module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subscribe
public import OAI.NumberTheory.Langlands.LatticeModifications.Forecourt.Stage.FundsBelow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt.TiltScale

/-!
# Charges under fixed-angle traversal

Specialize the subscribed comparison rules to wages that agree over poses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p}

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab AG AG.Space
open FieldSetup Scope.Quake

namespace Sunset.Tables

variable {s : Sunset l} (b : s.Tables)
  (q : l.Quake) (h : q.SoundWave) (f : Face) (a : Schedule S.clock)

abbrev sunlit := (b.table q h).plain f (a.paint f)

abbrev halo := (b.table q h).joint f (a.paint f)

variable [BM (Space l.ground.k)] [WTProgram (l.roster Unit)]

abbrev yieldOn (j e) (μ : (b.sunlit q h f a).book.Stamp) :=
  WTProgram.run (s.ord q h) (q.wheelDial h f a) () j e μ

variable {b q h f a}
variable {q' : l.Quake} {h' : q'.SoundWave} {g : Face} {c : Schedule S.clock}

lemma Turns.charge (w : b.Turns) {z : S.Leg}
    (rot : Rotate z q false q' false) (fit : s.Fits q)
    (left : q.shape.Ordinary) (right : q'.shape.Ordinary)
    (gf : g ⊆ f) (shift : ∀ i ∈ g, Jog.shift p z (a.color i) (c.color i))
    (u : (q.wheelDial h f a).Valid) (v : (q'.wheelDial h' g c).Valid)
    {μ : (b.sunlit q h f a).book.Stamp} {ν : (b.sunlit q' h' g c).book.Stamp}
    (hu : (b.sunlit q h f a).book.Trusted μ)
    (hv : (b.sunlit q' h' g c).book.Trusted ν)
    (cmp : (b.sunlit q' h' g c).FundsBelow (b.sunlit q h f a)
      (.ccw false false z) ν μ)
    {m} (ord : q.shape.order false = m ++ [z])
    (eu ev) (j e x) :
    b.yieldOn q' h' g c j e ν
        (MarkCH.rotation _ (m.map q.shape.step) [q.shape.step z] eu ev x)
      = (p : ℂ) ^ wordDim [q.shape.step z] * b.yieldOn q h f a j e μ x := by
  obtain ⟨r,hr,spec⟩ := w q q' h h' z f g a c rot fit left right gf shift u v
  have hx := (spec m ord eu ev j e).scale hv hu (cmp r hr) x
  rw [one_mul] at hx
  push_cast at hx
  exact hx

variable [Biv (Space l.ground.k)] [Crossing p l.ground.k S.n S.Emb]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k S.n S.Emb]

lemma Exchanges.charge (w : b.Exchanges) {R} (rd : b.Ready R)
    {k : l.Quake} {hk : k.SoundWave}
    (eq : q = k.bank false) (eq' : q' = k.bank true)
    (P : k.shape.Pivot) (fit : s.Fits k) (dv : k.Divided)
    {d : Face} {t : Schedule S.clock}
    (lft : Bank f a d t false) (rgt : Bank g c d t true)
    (u : (q.wheelDial h f a).Valid) (v : (q'.wheelDial h' g c).Valid)
    (br : k.Brackets d (t.paint d))
    {μ : (b.sunlit q h f a).book.Stamp} {ν : (b.sunlit q' h' g c).book.Stamp}
    {ω : (b.halo k hk d t).book.Stamp}
    (hu : (b.sunlit q h f a).book.Trusted μ)
    (hv : (b.sunlit q' h' g c).book.Trusted ν)
    (hw : ω.Calm)
    (cmp : (b.sunlit q h f a).FundsBelow (b.halo k hk d t) (.cross false false) μ ω)
    (cmp' : (b.sunlit q' h' g c).FundsBelow (b.halo k hk d t) (.cross false true) ν ω)
    (eu ev) (j e x) :
    b.yieldOn q h f a j e μ
        (MarkCH.act _ (Corr.cast ev eu (P.back l)) x)
      = b.yieldOn q' h' g c j e ν x := by
  subst q q'
  obtain ⟨r,hr,spec⟩ := w k hk P f g d a c t fit dv lft rgt u v br
  have left := cmp Eq fun i j h => rd.left k hk i j h.1 h.2
  have hx := spec j e hv hu (Ordnance.Interval.listener_wall hw) (cmp' r hr) left x
  rw [Ordnance.Interval.ratio, one_mul, one_mul, one_mul] at hx
  exact hx.symm

end Sunset.Tables
end OAI.NumberTheory.Langlands.LatticeModifications
