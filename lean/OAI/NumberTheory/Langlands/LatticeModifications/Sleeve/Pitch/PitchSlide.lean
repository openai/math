module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.FullPin
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.ShareTransfer

/-!
# Shifting between worn tokens
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Pitch
variable {p : Plan s v Z} {i : ℕ} {z : Z} {D : Pitch p i z} {ok : D.Stamp}

variable {a : Bool} {w : Qty} {u : ℚ} {A : Batch M.N} {t : D.Token w A} {c : ℝ}

lemma tight (l : D.Works ok) (g : D.Cropped a w u A c) (k : ok w A t) :
    (D.belt a w u A c t).Tight (len _) where
  knit := g.knit
  joint r := l.joint (g.opened r)
  paid r n h :=
    l.paid (g.opened r) (g.opened ⟨n,h.trans r.2⟩) (g.down r n h)
  pinned := l.pinned k

lemma Worn.filled [LengthComplete (bowl s.U v.lamp).C]
    (l : D.Works ok) (cn : 0 ≤ c) {ε : ℝ}
    (g : D.Worn ok a w u A c (ε*c)) (k : ok w A t)
    (q : Quiet (D.d a) u (D.earn a w) ε) :
    (D.belt a w u A c t).Filled (len _) (D.flag a w u A) (ε*c) :=
  ⟨tight l g.cropped k,g.clamp k,spans_post l.scale l.sat (p.spans ..),q.scale cn⟩

variable {w' : Qty} {u' : ℚ} {A' : Batch M.N} {t' : D.Token w' A'}

abbrev fork (D : Pitch p i z) (a : Bool) (w w' : Qty) (x y : ℚ) (f : Tape M A A') :=
  D.trade (D.node a w x A) (D.node a w' y A') f

abbrev xBump (D : Pitch p i z) (a : Bool) (u : ℚ) := u + D.d a
abbrev yBump (D : Pitch p i z) (a : Bool) (u : ℚ) := u + 2 * D.d a

lemma slides (l : D.Works ok) (g : D.Cropped a w u A c) (g' : D.Cropped a w' u' A' c)
    (k : ok w A t) (k' : ok w' A' t') (f : Tape M A A')
    (kx : D.Earns (D.node a w (D.xBump a u) A) (D.node a w' (D.xBump a u') A') f)
    (ky : D.Earns (D.node a w (D.yBump a u) A) (D.node a w' (D.yBump a u') A') f) :
    (D.belt a w u A c t).Slide (D.belt a w' u' A' c t')
      ((p.move i z w w' f).post D.F)
      (D.fork a w w' (D.xBump a u) (D.xBump a u') f)
      (D.fork a w w' (D.yBump a u) (D.yBump a u') f) := by
  have x : Room (D.d a) u (D.xBump a u) := (tight l g k).room_x
  have y : Room (D.d a) u (D.yBump a u) := (tight l g k).room_y
  have x' : Room (D.d a) u' (D.xBump a u') := (tight l g' k').room_x
  have y' : Room (D.d a) u' (D.yBump a u') := (tight l g' k').room_y
  obtain ⟨bot,pd,comm⟩ := l.neutral k k' f
  refine ⟨(act_transfer l.sat t t' (l.pinned k) (l.pinned k') pd comm).post D.F,
    l.paid (g.opened x) (g'.opened x') kx, l.paid (g.opened y) (g'.opened y') ky, ?_,
    l.switch _ _ _ _ f (g.opened y) (g'.opened y') (g.opened x) (g'.opened x') ky.base
      (g'.down y' x'.1 x'.2).base (g.down y x.1 x.2).base kx.base⟩
  have sw := l.switch _ _ (D.path a w 0) (D.path a w' 0) f (g.opened x) (g'.opened x')
    (g.opened ⟨le_rfl,x.1.trans x.2⟩) (g'.opened ⟨le_rfl,x'.1.trans x'.2⟩) kx.base
    (g'.down x' le_rfl x'.1).base (g.down x le_rfl x.1).base bot
  exact (Mor.seq_assoc _ _ t'.v.hom).symm.trans <|
    (congrArg (· ≫ₐ t'.v.hom) sw).trans <|
    (Mor.seq_assoc ..).trans ((congrArg (_ ≫ₐ ·) comm).trans (Mor.seq_assoc ..).symm)
