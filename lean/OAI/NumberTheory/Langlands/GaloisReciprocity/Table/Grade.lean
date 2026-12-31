module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Solo
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# One leaf: erasing by a window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

private lemma cone {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (D E X : Biscore L) (g : X.pos + D.pos = X.pos + E.pos) (c : X.Comm E)
    (u t v : ℝ) :
    ((D.pos.ge u ⊓ X.pos.ge t) ⊔ X.pos.gt (-v)) ⊓ X.neg.ge v ≤ E.pos.ge (t+u+v) := by
  have e := earn (F:=X.pos) (a:=t) (G:=D.pos) (b:=u) inf_le_right inf_le_left
  rw [g,add_comm X.pos] at e
  have p := Biscore.splits_iff_proj.mp
    ((c.1.add X.respects_pos).flip (t+u)) v
  exact pay ((inf_le_inf_right _ (sup_le_sup_right e _)).trans p) inf_le_right c.1

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

variable (p : a.Main)

/-- Raw note. -/
def noisy (h) (v) := a.ask (a.D (some p) v h) (a.temp (1-a.e))

def clean (h) := a.ask (a.D (some p) 0 h) (a.temp (1-2*a.e))

lemma noisy_ge (h v) : a.note (some p) v ≤ (a.noisy p h v).yes := by
  refine a.zoom.monotone fun i => inf_le_right.trans ?_
  rw [temp,sub_mul,one_mul]
  exact Chamber.test_row _ h

/-- Lower threshold. -/
def high (s) := a.ask (a.X (some p) a.work) (a.temp s)

/-- Upper threshold. -/
def lowGrade (s) := a.ask (-a.X (some p) a.work) (a.temp (-(s+a.e)))

variable {A : a.Sub}

lemma cleanD (ha : A ≤ a.work) (h i) :
    (a.X (some p) A i).Comm (a.D (some p) 0 h i) := by
  refine ((a.sharp i _).sound.D_comm _ ha ?_).symm
  rw [map_zero]
  intro l n
  obtain ⟨k,_,rfl⟩ := not_not.mp n
  cases h <;> simp [mark,nib]

lemma grade (s h v) :
    (a.lowGrade p s).proj ((a.noisy p h v).yes ⊓ (a.high p s).yes) ≤ (a.clean p h).yes := by
  refine a.zoom.monotone fun i => ?_
  rw [show a.temp (1-2*a.e) i =
    a.temp s i + a.temp (1-a.e) i + a.temp (-(s+a.e)) i by unfold temp; ring]
  refine cone _ _ (a.X (some p) a.work i) ?_ (a.cleanD p le_rfl h i) ..
  rw [D,D,map_zero]
  exact (a.sharp i _).sound.erase_w _ _ h (a.row_work _)

def wipe (s) (x : a.scene.F) := (a.lowGrade p s).proj (x ⊓ (a.high p s).yes)

variable {x : a.scene.F}

lemma wipe_alive (h : x ≠ ⊥) : ∃ s, a.wipe p s x ≠ ⊥ :=
  a.cut_window (P:=a.X (some p) a.work) (fun i => (a.sharp i _).sound.X_bell _) h a.ep

lemma wipe_flat (s) (h : a.scene.Horiz x) : a.scene.Horiz (a.wipe p s x) :=
  (a.flatX' ..).proj (h.inf (a.flatX ..).1)

def guard := knot a.fee ⊓ knot (fun p : a.Main => a.peg (some p))

lemma X_fee (ha : A ≤ a.work) (i q) :
    (a.X (some p) A i).Comm (a.O q i) := by
  by_cases h : some p = q
  · subst q
    exact (a.sharp i _).X (ha.trans a.work_active)
  exact Biscore.comm_leftHom (a.apart i h).music ..

lemma X_pegs (ha : A ≤ a.work) (i q B) (b : B ≤ block {.z,.j}) :
    (a.X (some p) A i).Comm (a.X q B i) := by
  by_cases h : some p = q
  · subst q
    exact (a.sharp i _).sound.X_comm _ ha (b.trans (block_mono (by
      rintro _ hj ⟨_,_,rfl⟩; simp at hj)))
  exact Biscore.comm_leftHom (a.apart i h).music ..

variable {z : ℕ → ℝ}

lemma X_guard (ha : A ≤ a.work) :
    (a.ask (a.X (some p) A) z).Splits a.guard :=
  (Event.splits_knot fun q => (a.ask_comm (a.X_fee p ha · q)).1).inf
    (Event.splits_knot fun _ => a.peg_splits (a.X_pegs p ha · _))

lemma low_guard (s) :
    (a.lowGrade p s).Splits a.guard :=
  (Event.splits_knot fun _ => (a.ask_comm (fun i => (a.X_fee p le_rfl i _).flip_left)).1).inf
    (Event.splits_knot fun _ =>
      a.peg_splits (fun i B b => (a.X_pegs p le_rfl i _ B b).flip_left))

lemma X_clean (ha : A ≤ a.work) (q h) :
    (a.ask (a.X (some p) A) z).Comm (a.clean q h) := by
  by_cases e : p = q
  · subst q; exact a.ask_comm (a.cleanD p ha h)
  exact (a.soloX _ _).comm (a.soloD _ _ _) (fun t => e (Option.some.inj t))

lemma low_X (ha : A ≤ a.work) (q s) :
    (a.lowGrade p s).Comm (a.ask (a.X (some q) A) z) := by
  by_cases e : p = q
  · subst q; exact a.ask_comm (fun i => ((a.sharp i _).sound.block_comm ha).flip_left)
  exact (a.soloX _ _).neg.comm (a.soloX _ _) (fun t => e (Option.some.inj t))

lemma clean_net (h) : Event.Net (fun p => a.clean p h) :=
  Event.Net.of_pair fun _ _ e =>
    (a.soloD _ _ _).comm (a.soloD _ _ _) (fun t => e (Option.some.inj t))

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
