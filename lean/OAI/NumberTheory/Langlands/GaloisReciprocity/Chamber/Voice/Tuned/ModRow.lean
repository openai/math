module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Twist
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rig.Foot
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid

/-!
# Lift invariance, erasure and contrast
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite R] [Fintype ι] [DecidableEq ι]
  {j : ι} {b : Rig U R ι}

namespace Voice.Tuned

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}
variable {r : ℝ} (h : V.Tuned r) {u : b.Sensor} (o : V.Row j u)
include h o

lemma erase_hidden (hid : V.Hidden) (v : b.Line j) :
    V.read b.back 1 + V.read (v.pick u) 1 = V.read b.back 1 + V.read (v.pick 0) 1 := by
  apply (h.pick o v).joint_eq (h.back hid) (h.clean v) (h.back hid)
    (v.back_off u) (v.back_off 0)
  intro i a x y
  refine and_congr_right fun e => ?_
  change x.1 = y.1 at e
  rw [v.same, v.same, e, add_left_inj, add_left_inj]

lemma erase_axes (v w : b.Line j) {s} (hj : j ∉ s)
    (hz : ∀ i, w.coef i - v.coef i ∈ zone s) :
    V.read (b.axes s) 1 + V.read (v.pick u) 1 =
      V.read (b.axes s) 1 + V.read (w.pick u) 1 := by
  apply (h.pick o v).joint_eq (h.axes s) (h.pick o w) (h.axes s)
    (v.axes_off u hj) (w.axes_off u hj)
  intro i a x y
  refine and_congr_right fun e => ?_
  have t := dot_eq (hz i) ((b.same_axes ..).mp e)
  rw [v.same, w.same, ← sub_add_cancel (w.coef i) (v.coef i), add_dotProduct,
      add_dotProduct, t, add_assoc, add_assoc, add_right_inj]

lemma shear_line {k} (s : b.Line k) (v w : b.Line j)
    (he : ∀ i, v.coef i + v.coef i k • (s.coef i - Pi.single k 1) = w.coef i) :
    (V.act s.shear).mapScore (V.read (v.pick u) 1) = V.read (w.pick u) 1 := by
  have hot : ((v.pick u).move s.shear).tag 1 = (w.pick u).tag 1 := by
    apply Rig.Pick.hot
    simp only [Rig.Pick.same_move, v.same, w.same, s.dot, he]
    intros; trivial
  rw [(h.pick o v).act]
  unfold read; rw [hot]

lemma shear_single (s : b.Line j) :
    (V.act s.shear).mapScore (V.read ((b.single j).pick u) 1) =
      V.read (s.pick u) 1 := by
  apply h.shear_line o
  intro i
  rw [(b.single j).pivot, one_smul]
  exact add_sub_cancel _ _

variable [Nontrivial R]

lemma lift_single (v : b.Line j) (e : v.Lifts (Pi.single j 1)) :
    V.read ((b.single j).pick u) 1 = V.read (v.pick u) 1 := by
  let s := ({j} : Set ι)ᶜ
  have jn : j ∉ s := by simp [s]
  have a : (h.axes s).key.Respects (V.read ((b.single j).pick u) 1) := by
    have ap := (b.single j).apart_axes u jn (by
      intro i k hk
      exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem (show j ∈ sᶜ from jn) hk).symm _)
    exact ((h.axes s).comm (h.pick o _) ap.symm).1
  have c := a.push (V.act v.shear)
  rw [h.shear_single o, h.fix_other v e] at c
  apply a.cancel c
  exact h.erase_axes o _ _ jn (by
    intro i k hk
    have z : k = j := by simpa [s] using hk
    rw [z, Pi.sub_apply, v.pivot, Rig.Line.pivot, sub_self])

lemma lift (v w : b.Line j) {x} (e : v.Lifts x) (g : w.Lifts x) :
    V.read (v.pick u) 1 = V.read (w.pick u) 1 := by
  let t : b.Line j :=
    ⟨fun i => w.coef i - v.coef i + Pi.single j 1, by
      intro i; simp [w.pivot, v.pivot]⟩
  have ht : t.Lifts (Pi.single j 1) := by
    intro i k
    simp only [t, Pi.add_apply, Pi.sub_apply, map_add, map_sub, e i k, g i k,
      sub_self, zero_add]
    by_cases z : k = j <;> simp [z]
  rw [← h.shear_single o v, h.lift_single o t ht]
  apply h.shear_line o
  intro i
  rw [t.pivot, one_smul]
  dsimp [t]
  abel

lemma contrast {k} (v : b.Line j) (w d : b.Line k)
    (hv : ∀ i, v.coef i k = 0) (hd : ∀ i, d.coef i j = 0)
    (he : ∀ i, w.coef i = d.coef i + v.coef i)
    {x} (e : d.Lifts x) :
    (V.read (v.pick u) 1 + V.read (w.pick u) 1) + V.read (b.coord j) (-1) =
      V.read (b.panel (Submodule.span R {x})) 1 := by
  have eq : V.read (v.pick u) 1 + V.read (w.pick u) 1 =
      V.read (v.pick u) 1 + V.read (d.pick 0) 1 := by
    apply (h.pick o w).joint_eq (h.pick o v) (h.clean d) (h.pick o v)
      (v.off u w u hv) (v.off u d 0 hv)
    intro i a x y
    rw [v.same, w.same, d.same]
    apply and_congr_right
    intro z
    simp only [he, add_dotProduct, add_assoc, z, add_left_inj, Pi.zero_apply]
  have n : V.read (b.coord j) (-1) = V.read (v.pick u) (-1) := by
    unfold read; rw [v.cold]
  rw [eq, n, ← h.pure d e, add_comm]
  have a := (h.pick o v).respects_off (h.clean d) (d.off 0 v u hd)
  exact a.neg_pos_add

end Voice.Tuned

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
