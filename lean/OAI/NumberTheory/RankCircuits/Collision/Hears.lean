/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

@[trop_unfold]
def Hears (g : Scale) (X : V.Flag) (i : V ⟶ₕ W) (Y : W.Flag) : Prop := g.Tiny (X.leak i Y)

namespace Hears

variable {X Z : V.Flag} {Y T : W.Flag} {i i' : V ⟶ₕ W}

theorem via (h : X.Via i Y) : Hears g X i Y := by
  unfold Hears; rw [h.leak]; rtrop only

theorem weaken {f : Scale} (h : Hears g X i Y) (hf : f ≤ g) : Hears f X i Y := by rtrop

theorem zero (X : V.Flag) (Y : W.Flag) : Hears g X 0 Y := by
  rtrop only [X.leak_zero Y]

theorem add (h : Hears g X i Y) (k : Hears g Z i T) : Hears g (X+Z) i (Y+T) := by
  rtrop only [h, k, (X+Z).leak_nonneg i (Y+T), X.leak_add_add i Y Z T]

theorem sup (h : Hears g X i Y) (k : Hears g Z i T) : Hears g (X⊔Z) i (Y⊔T) := by
  rtrop [Flag.leak_sort i X Z Y T, (X⊓Z).leak_nonneg i (Y⊓T), (X⊔Z).leak_nonneg i (Y⊔T)]


theorem inf (h : Hears g X i Y) (k : Hears g Z i T) : Hears g (X⊓Z) i (Y⊓T) := by
  rtrop [Flag.leak_sort i X Z Y T, (X⊓Z).leak_nonneg i (Y⊓T), (X⊔Z).leak_nonneg i (Y⊔T)]

theorem shift (h : Hears g X i Y) (a ma) : Hears g (X.shift a ma) i (Y.shift a ma) := by
  unfold Hears; rw [Flag.leak_shift]; exact h

theorem scale (h : Hears g X i Y) {a ma} (ha : g.Mod a) :
    Hears g (X.scale a ma) i (Y.scale a ma) := by
  unfold Hears; rw [Flag.leak_scale]; rtrop

theorem seg (h : Hears g X i Y) (k : Hears g Z i T) (a) :
    Hears g (X.seg Z a) i (Y.seg T a) :=
  (h.scale (by rtrop only)).add (k.scale (by rtrop only))

theorem plus (h : Hears g X i Y) (k : Hears g X i' Y) : Hears g X (i+i') Y := by
  rtrop [X.leak_add i Y i', X.leak_nonneg (i+i') Y]

theorem trans {S : U.Flag} {j : W ⟶ₕ U} (h : Hears g X i Y) (k : Hears g Y j S) :
    Hears g X (j.comp i) S := by
  rtrop [X.leak_comp i Y j S, X.leak_nonneg (j.comp i) S]


theorem smul (h : Hears g X i Y) {u : V.Aut} {v : W.Aut}
    (eq : i.comp u.hom = v.hom.comp i) :
    Hears g (u • X) i (v • Y) := by
  unfold Hears at *
  rw [Flag.smul_eq, Flag.smul_eq, Iso.leak_move, eq, Iso.leak_move_right]
  rwa [show v.symm.hom.comp (v.hom.comp i) = i by ext; simp]

theorem order (h : X ≤ Z) : Hears g X (Hom.id V) Z := by
  unfold Hears; rw [Flag.leak_id, Flag.over_of_le h]; rtrop only

theorem const (i : V ⟶ₕ W) (a ma) : Hears g (V.const a ma) i (W.const a ma) :=
  via (fun t => by simp; split <;> simp)

end Hears

end OAI.NumberTheory.RankCircuits.Collision
