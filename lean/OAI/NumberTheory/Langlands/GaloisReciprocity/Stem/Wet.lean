module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Windows
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stem

open ArithmeticIntersections Arith OrderDual
open scoped Ac

namespace Wet
variable {R S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}

private theorem sp_unique [R.IsDense] (s t : Specialization v) [s.Good] [t.Good]
    (a b) (A : R.Bundle) :
    s.sp a b A = t.sp a b A :=
  funext fun x => closure_minimal
    (fun _ hx => (s.sp_eq_spRat a b hx).trans (t.sp_eq_spRat a b hx).symm)
    (isClosed_eq (s.continuous_sp a b A) (t.continuous_sp ..)) (A.dense x)

private theorem iso_sp (s : Specialization v) [s.Good] (a b) (A B : R.Bundle)
    (i : IsoA A.obj B.obj) (x : B.Cut) :
    ((v.reduce a b).map i.hom).pull (s.sp a b B x) =
      s.sp a b A ((A.map B i.hom).pull x) := by
  apply le_antisymm
  · change ((v.reduce a b).iso i).hom.pull _ ≤
      s.sp a b A ((A.mapIso B i).hom.pull _)
    rw [IsoA.pull_eq_push,IsoA.pull_eq_push]
    exact s.push_sp_le _ _ B A i.inv le_rfl
  · rw [← Mor.push_le_iff]
    exact s.push_sp_le _ _ A B i.hom (Mor.push_le_iff.mpr le_rfl)

variable (h : r.Reflects v w) {A B : R.Bundle} {X Y : S.Bundle}
  (m : Mirror r A X)

private def view (a b : ℝ) : Sb (v.reduce a b A.obj) ≃o
    (Sb (w.reduce (-b) (-a) X.obj))ᵒᵈ :=
  (h.windowCutEquiv (add_neg_cancel a) (add_neg_cancel b) A).trans
    ((w.reduce (-b) (-a)).iso m.iso).sub.symm.dual

private theorem read (a b x) :
    (view h m a b x).ofDual = ((w.reduce (-b) (-a)).map m.iso.hom).pull
      (h.windowCut (add_neg_cancel a) (add_neg_cancel b) A x) :=
  rfl

private theorem length' (a b x) :
    rk (view h m a b x).ofDual = R.deg (v.reduce a b A.obj) - rk x := by
  rw [read]
  change rk (((w.reduce (-b) (-a)).iso m.iso).hom.pull _) = _
  rw [IsoA.pull_eq_push, rk_sb,
    S.deg_push_of_monic ((w.reduce (-b) (-a)).iso m.iso).inv_monic]
  exact h.rk_windowCut ..

private theorem length (a b x) : rk (view h m a b x) = rk x := by
  have e := length' h m a b ⊥
  rw [map_bot, ofDual_bot, rk_sb_bot, sub_zero] at e
  change rk (toDual (view h m a b x).ofDual) = _
  rw [rk_toDual, Ranked.dualOffset_eq, rk_sb_bot, e, length']
  ring

private theorem spec [S.IsDense] (s : Specialization v) (t : Specialization w)
    [s.Good] [t.Good] (a b x) :
    (view h m a b (s.sp a b A x)).ofDual =
      t.sp (-b) (-a) X (m.cut x).ofDual := by
  rw [read, h.windowCut_sp, sp_unique (h.spec s) t,
    iso_sp t (-b) (-a) X (r.bundle A) m.iso]
  rfl

private theorem slide {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) (x) :
    (view h m c d ((v.slide a b c d _).push x)).ofDual =
      (w.slide (-d) (-c) (-b) (-a) _).pull (view h m a b x).ofDual := by
  rw [read, read, h.windowCut_push_slide (add_neg_cancel a) (add_neg_cancel b)
      A x _ _ ha hb,
    ← Mor.seq_pull, ← Mor.seq_pull, w.slide_nat]

private theorem push (n : Mirror r B Y) {f g} (e : m.Agrees n f g) (a b x) :
    (view h n a b (((v.reduce a b).map f).push x)).ofDual =
      ((w.reduce (-b) (-a)).map g).pull (view h m a b x).ofDual := by
  rw [read, read, h.windowCut_push _ _ A B, ← Mor.seq_pull, ← Mor.seq_pull,
    ← AF.map_seq, ← AF.map_seq, e]

end Wet

theorem windows [HaveCanSpec] {E B : Base} [E.Valid] [B.Valid]
    {r : Reversal E.R B.R} (h : E.Dual B r) :
    Nonempty (Windows r B.P) := by
  have hr (p) : r.Reflects (E.P.place p) (B.P.place p) := h.place _ _
  have (P : Base) [P.Valid] (p) : (P.P.spec p).Good := HaveCanSpec.good _
  exact ⟨{
    send := fun m p => Wet.view (hr p) m
    length := fun m p => Wet.length (hr p) m
    spec := fun m p => Wet.spec (hr p) m (E.P.spec p) (B.P.spec p)
    slide := fun m p => Wet.slide (hr p) m
    push := fun e p => Wet.push (hr p) _ _ e
  }⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Stem
