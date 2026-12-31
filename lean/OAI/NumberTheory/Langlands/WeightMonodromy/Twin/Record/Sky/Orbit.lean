module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Combine
import OAI.NumberTheory.Langlands.Grading.Copies
import OAI.NumberTheory.Langlands.Panel.Session.SessionEval

/-! Recovery on a lift. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record
open _root_.NumberField _root_.Filter Vertical Panel Session
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

structure Sky (v : FinPlace F) where
  mem : v ∈ R.T
  lift (i) : Vertical.Lift (R.scene i) v
  height : ∃ m, R.Height m

namespace Sky

open Geometry.Langlands

variable {R} {v : FinPlace F} (s : R.Sky v)

include s in theorem live : R.Live := by
  obtain ⟨m, hm⟩ := s.height
  exact ⟨v, m, s.mem, hm⟩

def ray : CutSeq.Ray R.S.cuts R.S.cuts :=
  R.S.grade (Y := R.S.X) R.S.size fun i => (s.lift i).grade

def grid (m : ℕ → ℝ) : R.Grid :=
  fun g i => ((s.lift i).view (m i) g).layout

lemma clean (m g) : R.S.Clean (s.grid m g) := R.S.clean_split _

variable [Session.Moves]

lemma sound : s.ray.Sound := R.S.ops.grade _ _

lemma carries : R.S.Carries R.S s.ray := R.S.ops.grade_carries _ _

lemma fixes {b x} (hx : R.Leaf b x) : s.ray x = x := by
  obtain ⟨_, h, rfl⟩ := hx
  exact s.carries.book h

variable {m : ℕ → ℝ}

lemma y (hm : R.Height m) (o b g) :
    s.ray (R.y o b (R.high v m) g) = R.y o b (s.grid m) g := by
  apply (R.S.ops.grade_copies R.S.size _ (R.clean_high v m g) (s.clean m g) ?_).eval
    (R.calm_y o b g)
  intro ε hε
  filter_upwards [R.tiny.eventually (gt_mem_nhds hε), hm.window] with i hi hy
  exact ((s.lift i).copies hy g).mono hi.le

variable [BookAPI] [Session.API] [FrameAPI] [TileAPI]

theorem orbit (hm : R.Height m) (o : Cut) (ho : A.Full o.post) (g b) :
    s.ray (R.peak b) = R.loud o ho (s.grid m) g b ∧
    ConeOpposite (s.ray (R.peak b)) (R.J o b) := by
  rw [← R.loud_eq s.mem hm o ho g b]
  have E : s.ray.act ∘ (R.y o b (R.high v m) ∘ A.ykey ho g) =
      R.y o b (s.grid m) ∘ A.ykey ho g := funext fun _ => s.y hm o b _
  have h := (R.loud_spec o ho (s.clean m) g b).2
  unfold Record.loud
  rw [← E] at h ⊢
  apply h.carries s.sound.contraction s.sound.norm
  rw [R.energy_J]
  exact (R.recovery_loud s.mem hm o ho g b).symm.energy.ge

theorem recovery (b) :
    FrameRecovery (s.ray (R.base b)) (s.ray (R.peak b)) (R.reg b).full (R.reg b).neg
      (Nat.card A.I) (Nat.card A.I) := by
  have h := (s.live.recovery b).map s.sound.contraction s.sound.norm
  rw [s.fixes (R.leaf_full b), s.fixes (R.leaf_neg b)] at h
  exact h (s.live.recovery b).opp

theorem axes (fit : A.Fits) (q : Bool) :
    Axes (s.ray.act ∘ R.base) (R.L (front q)) ∧
      s.ray (both R.base) = both (s.ray.act ∘ R.base) := by
  let o := front q
  have e (b) : ConeOpposite (s.ray (R.base b)) (s.ray (R.L o b)) := by
    rw [s.fixes (R.leaf_L o b)]
    obtain ⟨_, hm⟩ := s.height
    refine (R.ends o b).bridge ?_ (s.orbit hm o (fit _) 1 b).2
    rw [R.energy_L, R.energy_J]
    exact s.recovery b
  have h := (s.live.axes fit q).map s.sound.contraction s.sound.norm e
  rwa [show s.ray.act ∘ R.L (front q) = _ from funext fun b => s.fixes (R.leaf_L _ b)] at h

def lens (fit : A.Fits) : R.Lens fit where
  C := s.ray (both R.base)
  x := s.ray (R.base false)
  L q := both (R.L (front q))
  color := R.color fit
  slider q := by rw [(s.axes fit q).2, ← R.L_home fit q]; exact (s.axes fit q).1.slider
  fixed z := (s.carries.gate _ _).symm.trans (congrArg _ (s.live.scalar z))

theorem anchor (fit : A.Fits) (hm : R.Height m)
    (ha : ∀ g, R.S.Aligns (s.grid m g) (R.high v m g)) :
    s.ray (both R.base) = both R.base := by
  rw [(s.axes fit false).2]
  congr 1
  ext1 b
  have e : s.ray (R.peak b) = R.peak b := by
    let o := front false
    rw [(s.orbit hm o (fit _) 1 b).1]
    apply Eq.trans _ (R.loud_eq s.mem hm o (fit _) 1 b)
    unfold Record.loud
    exact congrArg frameSum (funext fun _ =>
      R.S.eval_aligns (s.clean m _) (ha _) (R.calm_y o b _))
  exact (s.recovery b).symm.add.symm.trans ((congrArg (fun x => coneAdd x _) e).trans
    (s.live.recovery b).symm.add)

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Sky
