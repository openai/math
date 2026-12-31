module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ticket
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop

/-!
# Three-operand pads with external shields
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


/-- The three leaves are activation, wound channel, and static score. -/
structure Tri (f : Frame c K) (s : Side) (b : Band) (S : Static) (A : Alphabet) where
  fire : f.Fire s S A
  q : f.Pane s b → S.Flag A
  t : S.Flag A

variable {A Y : Alphabet}

lemma play_stack (X : Screen S) (x : S.Flag A) (y : S.Flag Y) :
    X.play (stack x y) = X.adjoin (X.play x) y :=
  X.play_adjoin ..

lemma stack_zero (x : S.Flag A) (Y : Alphabet) :
    stack x (0 : S.Flag Y) = S.run (.left A Y) x := by simp [stack]

lemma adjoin_spin (h : F.SlotLaw) {z : Shape K} (p : Pixel z)
    (q : p.pane → S.Flag A) (u : Coupon (F.slot z)) (y : S.Flag Y) :
    (F.slot z).adjoin (spin p q u) y =
      spin p (fun i => stack (q i) y) u := by
  apply p.flag_ext h
  intro i
  rw [Beam.flag_adjoin, proj_spin _ _ _ h, adjoin_reel, proj_spin _ _ _ h]
  rfl

namespace Tri
variable (x : Tri f s b S A)

/-- Activated pad. -/
def pad (h : Setup F C f) (u : Coupon (F.slot (f.X s b))) :=
  (F.reduce (f.X s b)).flag (h.echo x.fire) +
    spin (f.pix s b) x.q u + (F.slot _).play x.t


variable {Z : Screen S}

/-- Local computation at a pane, or on a lens starting in the pane. -/
def showAt (h : Setup F C f) (i : f.Pane s b) (B : Beam F.board Z) (u : Coupon Z) :=
  B.flag (h.echo x.fire) + reel (x.q i) u + Z.play x.t

/-- Extend, splitting a static adjunct into three shields. -/
def split (a e d : S.Flag Y) : Tri f s b S (A.prod Y) where
  fire j := stack (x.fire j) a
  q i := stack (x.q i) e
  t := stack x.t d

/-- Primary extension: put the whole adjunct in the activation. -/
def base (d : S.Flag Y) : Tri f s b S (A.prod Y) where
  fire j := stack (x.fire j) d
  q i := S.run (.left _ _) (x.q i)
  t := S.run (.left _ _) x.t

lemma base_eq (d : S.Flag Y) : x.base d = x.split d 0 0 := by
  simp [base, split, stack_zero]

lemma split_pad (h : Setup F C f) (u) (a e d : S.Flag Y) :
    (x.split a e d).pad h u =
      (F.slot _).adjoin (x.pad h u) (a+e+d) := by
  rw [pad, pad, Screen.adjoin_add, Screen.adjoin_add, adjoin_spin h.slot]
  simp [split, h.echo_adjoin, play_stack]

lemma base_pad (h : Setup F C f) (u) (d : S.Flag Y) :
    (x.base d).pad h u = (F.slot _).adjoin (x.pad h u) d := by
  simp [base_eq, split_pad]

lemma split_showAt (h : Setup F C f) (i) (B : Beam F.board Z) (u)
    (a e d : S.Flag Y) :
    (x.split a e d).showAt h i B u =
      Z.adjoin (x.showAt h i B u) (a+e+d) := by
  rw [showAt, showAt, Screen.adjoin_add, Screen.adjoin_add, adjoin_reel]
  simp [split, h.echo_adjoin, play_stack]
  rfl

lemma base_showAt (h : Setup F C f) (i) (B : Beam F.board Z) (u)
    (d : S.Flag Y) :
    (x.base d).showAt h i B u = Z.adjoin (x.showAt h i B u) d := by
  simp [base_eq, split_showAt]

lemma dist_wind (h : Setup F C f) (u) :
    dist (x.pad h 0) (x.pad h u) ≤ dist u 0 := by
  unfold pad spin
  apply (dist_sum_le ..).trans
  rw [dist_self, add_zero]
  apply (dist_sum_le ..).trans
  rw [dist_self, zero_add]
  apply (dist_sum_le ..).trans
  rw [dist_self, zero_add, Rack.dist_run, dist_comm]

/-- Local mask formula. -/
lemma mask (h : Setup F C f) (i) {a : Shape K} (ha : a.Mask ((f.pix s b).shape i))
    (u : Coupon (F.slot (f.X s b))) (g : f.Pane s b → Equiv.Perm A) :
    let B := F.res (ha.trans ((f.pix s b).partition.mask i))
    B.flag ((f.pix s b).rotate g (x.pad h u)) =
      rename (g i) (x.showAt h i (B.comp (F.reduce _)) (B.flag u)) := by
  dsimp only
  let px := f.pix s b
  have he : F.res (ha.trans (px.partition.mask i)) =
      (F.res ha).comp (px.proj F i) := h.slot.crop_trans ha.starts _
  rw [he, Beam.flag_comp, px.proj_rotate h.slot, rename, Beam.flag_run]
  rw [pad, px.proj_add h.slot, px.proj_add h.slot, proj_spin _ _ _ h.slot]
  simp [showAt, rename, (h.slot.res_exact ha).flag_add, px]

/-- The gates agree under a choice of shield. Use static conditions,
with only the wound channel operand approximate. -/
def Shield (d : S.Flag Y) (i : f.Pane s b)
    (g k : Equiv.Perm (A.prod Y)) : Prop :=
  ∃ a e w : S.Flag Y,
    a+e+w = d ∧
    (∀ j, rename g (stack (x.fire j) a) = rename k (stack (x.fire j) a)) ∧
    mist (rename g (stack (x.q i) e)) (rename k (stack (x.q i) e)) ≤
      c.z (-100000000) ∧
    rename g (stack x.t w) = rename k (stack x.t w)

lemma rename_showAt (h : Setup F C f) (i) (B : Beam F.board Z) (u) (g : Equiv.Perm A) :
    rename g (x.showAt h i B u) =
      B.flag (h.echo (fun j => rename g (x.fire j))) +
        reel (rename g (x.q i)) u + Z.play (rename g x.t) := by
  simp [showAt, rename, h.echo_run, Screen.play_run]

private lemma static_gap (u : Coupon Z) (a b : S.Flag A) :
    mist (reel a u) (reel b u) ≤ mist a b :=
  (mist_add_same ..).trans (mist_play _ _ _)

variable {x} in
lemma Shield.local_gap (h : Setup F C f) {d : S.Flag Y} {i} {g k}
    (hs : x.Shield d i g k) (B : Beam F.board Z) (u) :
    mist (rename g ((x.base d).showAt h i B u)) (rename k ((x.base d).showAt h i B u)) ≤
      c.z (-100000000) := by
  obtain ⟨a,e,w,rfl,he,hq,ht⟩ := hs
  rw [base_showAt, ← split_showAt, rename_showAt, rename_showAt]
  dsimp only [split]
  rw [funext he, ht]
  apply (mist_add_same ..).trans
  apply (mist_add ..).trans
  rw [mist_self, zero_add]
  exact (static_gap ..).trans hq

variable {d : S.Flag Y}

/-- Asset for passing from the tower to the working slot: under an auxiliary
gate G, activation looks as if seen through the tower shear. -/
def Pass (d : S.Flag Y) (i : f.Pane s b) (g shear : Equiv.Perm (A.prod Y)) : Prop :=
  ∃ G, x.Shield d i g G ∧
    (∀ j, rename G (stack (x.fire j) d) = rename shear (stack (x.fire j) d)) ∧
    mist (rename G (S.run (.left _ _) (x.q i))) (S.run (.left _ _) (x.q i)) ≤
      c.z (-100000000) ∧
    rename G (S.run (.left _ _) x.t) = S.run (.left _ _) x.t

/-- Alternative pad differs from primary in the activator table alone. -/
def twist (y : f.Fire s S (A.prod Y)) : Tri f s b S (A.prod Y) where
  fire := y
  q i := S.run (.left _ _) (x.q i)
  t := S.run (.left _ _) x.t

variable {x} in
lemma Pass.local_gap (h : Setup F C f) {i} {g shear}
    (hs : x.Pass d i g shear) (y) (B : Beam F.board Z) (u) :
    mist (rename g ((x.base d).showAt h i B u)) ((x.twist y).showAt h i B u) ≤
      mist (rename shear (B.flag (h.echo (x.base d).fire))) (B.flag (h.echo y)) +
        2 * c.z (-100000000) := by
  obtain ⟨G,hg,he,hq,ht⟩ := hs
  rw [two_mul, ← add_assoc, add_comm _ (c.z _)]

  refine (mist_triangle ..).trans (add_le_add (hg.local_gap h B u) ?_)
  rw [rename_showAt, showAt]
  dsimp only [twist, base]
  rw [funext he, ht]
  apply (mist_add_same ..).trans
  apply (mist_add ..).trans
  apply add_le_add _ ((static_gap ..).trans hq)
  simp [rename, h.echo_run]

end Tri
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
