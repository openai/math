module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Stage.Depth
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Trial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Fit

/-!
# High layout, with room to move

Layout-independent part of the Hodge file. We have a lens and
main high markers with three windows: broad, terminal, center.
After any local Galois shift we have an almost-full patch
at all three widths (individually exact weights).
These windows fit for moving our markers through zero-degree trials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Sight ArithmeticGeometry.Langlands.Adic Filter

/-- Trial of degree zero at both ends. -/
structure Still {p : ℕ} [Fact p.Prime] {d : Drift p} (q : d.Trial) : Prop where
  dt : q.dt = 0
  dc : q.dc = 0

/-- Suitable denominator and sufficient contact for Hodge experiments. -/
structure AllowedTrial {p : ℕ} [Fact p.Prime] {d : Drift p}
    (s : Stage) (q : d.Trial) : Prop extends Still q where
  denom : q.denom = s.denom p
  contact : (s.contact : ℝ) ≤ q.contact

/-- Main markers of a Hodge file. -/
structure Motion (p : ℕ) [Fact p.Prime] (s : Stage) (ε : ℝ) (X : GradeSys) where
  b_le : s.b ≤ s.m ^ 2
  W : PosReal
  w : PosReal
  v : PosReal
  n : ℕ+
  n_ge : s.m ≤ n
  W_eq : W.val = (n : ℕ) * w.val
  w_eq : w.val = s.denom p * v.val
  S : GradeSys.{0}
  G : Type
  [mul : Mul G]
  H : ℝ
  ρ : Gp p → G
  lens : Lens X S G H
  markers : Shares.{0}
  total : markers.total = 1
  label : markers → AbsGal ℚ
  line : Line G H markers
  clear {d : Drift p} (q : d.Trial) : AllowedTrial s q → Clear q G
  mobile {d : Drift p} (q : d.Trial) (h : AllowedTrial s q) (j : markers) :
    Mobile q w v s.m (line.mark j)
  fit_W (g) : lens.Fit (line.shift 0 (ρ g)) W ε
  fit_w (g) : lens.Fit (line.shift 0 (ρ g)) w ε
  fit_v (g) : lens.Fit (line.shift 0 (ρ g)) v ε

attribute [instance] Motion.mul

def Motion.rotate {p : ℕ} [Fact p.Prime] {s ε X} (m : Motion p s ε X)
    (g : Gp p) : Line m.G m.H m.markers :=
  m.line.shift 0 (m.ρ g)

/-- Sequence of files on a run. -/
structure MotionSeq (p : ℕ) [Fact p.Prime] (r : Run) (X : GradeSeq r.u) where
  ε : ℕ → ℝ
  err : Tendsto ε r.u.f (nhds 0)
  atIndex (i : ℕ) : Motion p (r.s i) (ε i) (X.sys i)

namespace MotionSeq

variable {p : ℕ} [Fact p.Prime] {r : Run} {X : GradeSeq r.u}
  (M : MotionSeq p r X)

abbrev W (i : ℕ) := (M.atIndex i).W
abbrev w (i : ℕ) := (M.atIndex i).w
abbrev v (i : ℕ) := (M.atIndex i).v

def D₁ : WidthDiv r.u M.W M.w :=
  ⟨fun i => (M.atIndex i).n, .of_forall fun i => (M.atIndex i).W_eq⟩

def D₂ : WidthDiv r.u M.w M.v :=
  ⟨fun i => ⟨(r.s i).denom p, (r.s i).denom_pos p⟩, .of_forall fun i => (M.atIndex i).w_eq⟩

lemma broad : Tendsto (fun i => (M.D₁.n i : ℕ)) r.u.f atTop :=
  tendsto_atTop_mono (fun i => (M.atIndex i).n_ge) r.m_top

@[reducible] def A : GradeSeq r.u where
  sys i := (M.atIndex i).S
  bound := ⟨1, .of_forall fun i => (M.atIndex i).lens.target_mass.le⟩

abbrev G (i : ℕ) := (M.atIndex i).G
abbrev H (i : ℕ) := (M.atIndex i).H
abbrev ρ (i : ℕ) := (M.atIndex i).ρ

@[reducible] def L : LensSeq X M.A M.G M.H :=
  ⟨fun i => (M.atIndex i).lens⟩

@[reducible] def B : Batch r.u where
  shares i := (M.atIndex i).markers
  tendsto_total := tendsto_const_nhds.congr fun i => (M.atIndex i).total.symm

def main : Route M.G M.H M.B :=
  fun i => (M.atIndex i).line

def rotate (g : ℕ → Gp p) : Route M.G M.H M.B :=
  fun i => (M.atIndex i).rotate (g i)

variable (g : ℕ → Gp p)

theorem full_W : M.L.Full (M.rotate g) M.W :=
  M.L.full_of_fit _ _ M.err (.of_forall fun i => (M.atIndex i).fit_W _)

theorem full_w : M.L.Full (M.rotate g) M.w :=
  M.L.full_of_fit _ _ M.err (.of_forall fun i => (M.atIndex i).fit_w _)

theorem full_v : M.L.Full (M.rotate g) M.v :=
  M.L.full_of_fit _ _ M.err (.of_forall fun i => (M.atIndex i).fit_v _)

variable {d : ℕ → Drift p} (q : ∀ i, (d i).Trial)

theorem source_eq (h : ∀ i, Still (q i)) (x : ∀ i, (q i).U) :
    (fun i => src M.main M.ρ q i (x i)) =
      M.rotate (fun i => (q i).gt (x i)) := by
  funext i
  have ho : offT (q i) = 0 := by simp [offT, (h i).dt]
  rw [src, ho]
  rfl

theorem target_eq (h : ∀ i, Still (q i)) :
    tgt M.main M.ρ q = M.rotate (fun i => (q i).gc) := by
  funext i
  have ho : offC (q i) = 0 := by simp [offC, (h i).dc]
  rw [tgt, ho]
  rfl

theorem pass (h : ∀ i, Still (q i)) (ha : ∀ᶠ i in r.u.f, AllowedTrial (r.s i) (q i)) :
    Pass M.L M.main M.ρ q M.w M.v where
  clear := ha.mono fun i hi => (M.atIndex i).clear _ hi
  ratio := ha.mono fun i hi => by rw [hi.denom]; exact (M.atIndex i).w_eq
  mobile := ⟨_, tendsto_natCast_atTop_atTop.comp r.m_top,
    ha.mono fun i hi => (M.atIndex i).mobile _ hi⟩
  source x := by rw [M.source_eq q h]; exact M.full_w _
  target := by rw [M.target_eq q h]; exact M.full_v _

end MotionSeq
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
