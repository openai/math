module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Alignment
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shuttle

/-!
# Through any alignment reachable by rotation

The same recipe as for permitting either low/high or high/low alignment,
even if the rotation needed to reach alignment has a block cut elsewhere.
Use `Alignment` on the rotated shape to understand the nodes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor FieldSetup Scope Tori
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a b c : S.QuakeShape}


namespace AnyCut

/-- Assemble path data for any nonempty finite composition of turns and back turns. -/
structure Arc (l : S.Scope p) (a b : S.QuakeShape) where
  k : S.Leg → ℤ
  n : ℕ
  map {x y} (h : turned k x = y) :
    (⟨a,x⟩ : l.Quake).String false ≃ (⟨b,y⟩ : l.Quake).String false
  spin {x y} (h : turned k x = y) : Quake.Spin n (map h)
  shuttle {x y} (h : turned k x = y) : Quake.Shuttle k (map h)
  neutral : Neutral l.perm (a.profile false).word ↔ Neutral l.perm (b.profile false).word

namespace Arc

lemma rotate {i} (r : QuakeShape.Rotate l.perm i a false b false)
    {x y} (h : turned (Quake.notch i) x = y) :
    Quake.Rotate i (⟨a,x⟩ : l.Quake) false ⟨b,y⟩ false := by
  subst y
  refine ⟨r, ?_, ?_, fun _ => rfl⟩
  · simp [turned, Quake.notch]
  · intro j ne
    simp [turned, Quake.notch, ne]

def turn {i} (r : QuakeShape.Rotate l.perm i a false b false) : Arc l a b where
  k := Quake.notch i
  n := 1
  map h := (rotate r h).equiv
  spin h := .forward (rotate r h)
  shuttle h := (rotate r h).shuttle
  neutral := ⟨fun g v t => (r.wheel.charge v t).trans (g v t),
    fun g v t => (r.wheel.charge v t).symm.trans (g v t)⟩

lemma rolls {i} (r : QuakeShape.Rotate l.perm i a false b false)
    {x y} (h : turned (Quake.notch i) x = y)
    (u : (⟨a,x⟩ : l.Quake).String false) :
    Quake.Rolls i u ((turn r).map h u) :=
  (rotate r h).rolls_equiv u

variable (e : Arc l a b) (f : Arc l b c)

lemma back {x y : S.Timbre p} (h : turned (-e.k) x = y) : turned e.k y = x := by
  rw [← h, ← turned_add, neg_add_cancel, turned_zero]

def symm : Arc l b a where
  k := -e.k
  n := e.n
  map h := (e.map (e.back h)).symm
  spin h := (e.spin (e.back h)).symm
  shuttle h := (e.shuttle (e.back h)).symm
  neutral := e.neutral.symm

lemma symm_map {x y} (h : turned (-e.k) x = y) :
    e.symm.map h = (e.map (e.back h)).symm := rfl

lemma via {x z : S.Timbre p} (h : turned (e.k + f.k) x = z) : turned f.k (turned e.k x) = z :=
  (turned_add ..).symm.trans h

def trans : Arc l a c where
  k := e.k + f.k
  n := e.n + f.n
  map h := (e.map rfl).trans (f.map (e.via f h))
  spin h := (e.spin rfl).trans (f.spin (e.via f h))
  shuttle h := (e.shuttle rfl).trans (f.shuttle (e.via f h))
  neutral := e.neutral.trans f.neutral

lemma trans_map {x z} (h : turned (e.k + f.k) x = z) :
    (e.trans f).map h = (e.map rfl).trans (f.map (e.via f h)) := rfl

end Arc

variable (e : Arc l a b) (h : Alignment l b)

abbrev rig : l.Rig where
  shape := b
  side := false
  active := h.low
  copies := h.m
  valid := h.arranged

abbrev nest : l.Nest :=
  ⟨a, h.low, 0 + disp (rig h).c l.perm (-e.k)⟩

theorem ready : (nest e h).Ready :=
  (e.shuttle (x := Cradle.residual _ _) rfl).symm.fits (rig h).fits

abbrev cradle : Cradle l a :=
  Cradle.of (nest e h) (ready e h)

/-- Used also with residual tags.
Move through-centers exactly to those of the aligned shape. -/
theorem transfer {x y} (t : turned e.k x = y) (B) :
    e.map t ((cradle e h).cm B x) = (h.cradle true).cm B y := by
  apply (e.map t).symm.injective
  rw [Equiv.symm_apply_apply]
  exact ((e.shuttle t).symm.carry rfl (rig h).fits (ready e h) B (QuotientGroup.mk 1)).symm

def spinner : (nest e h).Spinner where
  ready := ready e h
  rig := rig h
  k := e.k
  n := e.n
  e _ := e.map rfl
  spin _ := e.spin rfl
  cm _ B _ := transfer e h rfl B

theorem spun : (cradle e h).nest.Spun := ⟨spinner e h⟩

theorem shines (x : S.Timbre p) {β}
    (lit : (⟨b, turned e.k x⟩ : l.Quake).Lit h.low β) :
    (cradle e h).nest.Shines x :=
  ⟨spinner e h, β, lit⟩

include e h in
theorem neutral : Neutral l.perm (a.profile false).word :=
  e.neutral.mpr (rig h).neutral

end AnyCut

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
