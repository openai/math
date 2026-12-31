module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.WordCoh

/-!
# Console on generic arrows of a wire system

Validity, stability and frame soundness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open scoped Ac
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable (W : Wires A k)

def console (P : Pool W.Live) : Console P Subtype.val W.scalar :=
  Console.chosen ..

def consoleFrame (P : Pool W.Live) : W.Frame (W.console P).model :=
  ⟨(W.console P).put⟩

variable [W.Laws]

theorem valid : Console.Valid (fun x : W.Live => x.val) W.scalar where
  one := W.scalar_one
  add := W.scalar_add
  mul := W.scalar_mul
  nat a := fun f => W.scalar_nat a f
  tensor a X Y := (W.scalar_whisker a X Y).symm
  faithful V X Y f g h := by
    have p := W.whisker (X := X) (Y := Y) V.val V.property
    have e : (f - g) ▷ₐ V.val = 0 := by
      change (tRight V.val).map (f - g) = 0
      rw [AF.map_sub,h,sub_self]
    apply sub_eq_zero.mp
    rw [← W.score.rank_eq_zero, ← mul_eq_zero_iff_right p.pos.ne',
      ← p.rank (f-g), e]
    exact W.score.rank_zero

theorem clear_reorder {P : Pool W.Live} {u v : P.Word} {e : IsoA u.obj v.obj}
    (h : Screen.Reorder (label := fun x : W.Live => x.val) u v e) :
    W.score.Clear e.hom := by
  induction h with
  | refl => exact W.clear_aid _
  | trans _ _ i j => exact i.seq j
  | symm _ i => exact W.clear_inv i
  | pair _ _ _ _ i j => exact i.tensor j
  | assoc => exact W.clear_tAssoc ..
  | braid => exact W.clear_tBraid ..
  | left => exact W.clear_tLUnit ..
  | right => exact W.clear_tRUnit ..

theorem sound_of_stable {P : Pool W.Live} {d : Model k P} (F : W.Frame d)
    (h : F.screen.Stable)
    (hs : ∀ w a, F.put w (W.scalar a _) = algebraMap k _ a) :
    F.Sound where
  inj := h.inj
  mem := h.mem
  exists_put _ := h.exists_put _
  aid := h.aid
  add := h.add
  seq := h.seq
  scalar := hs
  pair := h.pair
  move := h.move
  same eq :=
    (Screen.Reorder.exists_of_rows_eq (fun x : W.Live => x.val) eq).elim fun _ r =>
      ⟨_, W.clear_reorder r, h.reorder r⟩

variable [HaveConsole] (P : Pool W.Live)

theorem console_faithful : (W.console P).Faithful :=
  HaveConsole.faithful P W.valid

theorem consoleFrame_stable : (W.consoleFrame P).screen.Stable :=
  HaveConsole.stable _ (W.console_faithful P)

theorem consoleFrame_sound : (W.consoleFrame P).Sound :=
  W.sound_of_stable _ (W.consoleFrame_stable P) (W.console P).scalar
