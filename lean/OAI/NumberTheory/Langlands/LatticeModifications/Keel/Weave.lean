module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorTack
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Cloth
public import OAI.NumberTheory.Langlands.AcToCategory

/-!
# A hinge criterion for positive matching

On a box indexed by the seed graph and nonnegative shift number,
stagger by fees increasing as (2-n)ε (thus *decreasing* in n, center zero).
Assume the positive-evaluation rolls read as intervals in a common
lattice, with the same width, ambient object and transporters;
we specify exactly the compatibility via `Cloth.Via`.
The live set may be restricted to strictly positive yaw.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open PIT DG _root_.CategoryTheory
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M}
  {J : UFrame ℕ} {s : Station I}
  {k : ℚ → Bool → Plate p} {v : ℕ → ℚ → Bool → Plate p}
  {a A : ℚ} {ε : ℕ → ℚ}

variable {C : Ac} [Abel C]

def shift (n : ℕ) : ℚ := 2 - n

theorem shift_succ_add_one (n : ℕ) : shift n.succ + 1 = shift n := by
  simp [shift, ← sub_sub]

/-- Geometry of a single live view on the roll. -/
structure Bolt (_ : Laminate J s k v a A ε) (R : C) (S : ℕ → C) where
  x : Qty
  y : ℚ
  live : XP.Live s.F a x y
  pos : 0 < y
  wire : C
  atts : (ℕ → Plate p) → Sb wire
  tide : Tide J s x atts
  c : Cloth wire R
  d (n) : Cloth wire (S n)
  c_hi : c.hi = atts (fun _ => k y false)
  c_lo : c.lo = atts (fun _ => k y true)
  d_hi (n) : (d n).hi = atts (fun j => v j (y + stagger ε (shift n) j) false)
  d_lo (n) : (d n).lo = atts (fun j => v j (y + stagger ε (shift n) j) true)

variable {L : Laminate J s k v a A ε}

namespace Bolt

variable {r r' : C} {u u' : ℕ → C}
  (b : Bolt L r u) (b' : Bolt L r' u')

/-- The previous vertical upper layer. -/
def prev (n : ℕ) : Sb b.wire :=
  b.atts (fun j => v j (b.y + stagger ε (shift n + 1) j) false)

theorem prev_succ (n) : b.prev n.succ = (b.d n).hi := by
  rw [prev, shift_succ_add_one, b.d_hi]

theorem hinge (n) :
    Hinge b.c.hi b.c.lo (b.d n).hi (b.d n).lo (b.prev n) := by
  rw [b.c_hi, b.c_lo, b.d_hi, b.d_lo]
  exact b.tide.hinge_signed L b.live b.pos (shift n)

def fold (n) : Fold b.c (b.d n) (b.prev n) :=
  (Fold.available (b.hinge n)).some

def Align (n) (f : r ⟶ r') (g : u n ⟶ u' n) : Prop :=
  ∃ p, b.c.Via b'.c p f ∧ (b.d n).Via (b'.d n) p g ∧ p.Sends (b.prev n) (b'.prev n)

end Bolt

variable {G : Graph} {T : Type*} [Category* T]

structure Weave (L : Laminate J s k v a A ε)
    (R : Roll G T C) (S : Roll (yard.box G) T C) where
  live (n) {x t} : R.live x t → S.live (n,x) t
  bolt (x t) (_ : R.live x t) : Bolt L (R.obj x t) (fun n => S.obj (n,x) t)
  step (n x t h) : ((bolt x t h).d n).Via ((bolt x t h).d n.succ) (aid _)
    (S.stroke (.horizontal (G := yard) (.step n) x) t)
  test (n x) {t u} (k : t ⟶ u) (ht hu) : (bolt x t ht).Align (bolt x u hu) n
    (R.map x k) (S.map (n,x) k)
  edge (n) {x y} (e : G.edge x y) (t hx hy) : (bolt x t hx).Align (bolt y t hy) n
    (R.stroke e t) (S.stroke (.vertical n e) t)

def Weave.tack {R S} (w : Weave L (R : Roll G T C) S) : Tack R S where
  live n := w.live n
  i n x t h := ((w.bolt x t h).fold n).i
  p n x t h := ((w.bolt x t h).fold n).p
  retract n x t h := ((w.bolt x t h).fold n).retract
  step n x t h := by
    let b := w.bolt x t h
    exact (b.fold n).step (b.fold _) (b.prev_succ n).ge (w.step n x t h)
  i_test n x t u k ht hu := by
    obtain ⟨_,a,b,c⟩ := w.test n x k ht hu
    exact ((w.bolt x t ht).fold n).i_sq ((w.bolt x u hu).fold n) a b c
  p_test n x t u k ht hu := by
    obtain ⟨_,a,b,_⟩ := w.test n x k ht hu
    exact ((w.bolt x t ht).fold n).p_sq ((w.bolt x u hu).fold n) a b
  p_edge n x y e t hx hy := by
    obtain ⟨_,a,b,_⟩ := w.edge n e t hx hy
    exact ((w.bolt x t hx).fold n).p_sq ((w.bolt y t hy).fold n) a b

variable {D E : Type*} [Category* D] [Category* E]

/-- Unpack a tack across a fully faithful functor. -/
def Tack.ofPost {F : D ⥤ E} (ff : F.FullyFaithful)
    {R : Roll G T D} {S : Roll (yard.box G) T D}
    (w : Tack (R.post F) (S.post F)) : Tack R S where
  live n := w.live n
  i n x t h := ff.preimage (w.i n x t h)
  p n x t h := ff.preimage (w.p n x t h)
  retract n x t h := by
    apply ff.map_injective
    erw [Functor.map_comp, ff.map_preimage, ff.map_preimage, CategoryTheory.Functor.map_id]
    exact w.retract ..
  step n x t h := by
    apply ff.map_injective
    erw [Functor.map_comp, ff.map_preimage, ff.map_preimage]
    exact w.step ..
  i_test n x _ _ k ht hu := by
    apply ff.map_injective
    erw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage]
    exact w.i_test n x k ht hu
  p_test n x _ _ k ht hu := by
    apply ff.map_injective
    erw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage]
    exact w.p_test n x k ht hu
  p_edge n _ _ e t hx hy := by
    apply ff.map_injective
    erw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage]
    exact w.p_edge n e t hx hy

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
