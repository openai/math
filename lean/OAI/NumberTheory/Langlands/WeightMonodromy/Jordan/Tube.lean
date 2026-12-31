module

public import OAI.NumberTheory.Langlands.UFrame.Snap
public import OAI.NumberTheory.Langlands.CenterDefs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ConeSum
import Mathlib.Tactic.LinearCombination

/-!
# Cone sequences with two levels of precision

Here the points in the arena cone are actual sequences. We use the exact cone
operations, and also use closeness (`Near`). Pairings are taken modulo
infinitesimals (`sn`), including between a bounded state and a growing
probe. Thus one can use a subadditivity argument on very large expressions
as if the quantities were ordinary reals. In such a pairing, the probe
may be replaced with a close one; the state is more precise and must usually
not be replaced.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Analysis.Langlands

/-- Fixed ultrafilter over ℕ. -/
abbrev U := UFrame.omega
abbrev H := U.H ℝ

/-- Snapped class function on real sequences, additive. -/
def sn : (ℕ → ℝ) →+ H where
  toFun f := U.snap (U.cls f)
  map_add' f g := map_add U.snap (U.cls f) (U.cls g)
  map_zero' := map_zero U.snap

theorem sn_mono : Monotone sn := by
  intro f g h
  exact U.snap_mono (by ultra with i; exact h i)

theorem sn_eq_zero (f : ℕ → ℝ) : sn f = 0 ↔ Infinitesimal (U.cls f) := U.snap_eq_zero

theorem sn_const (c : ℝ) : sn (fun _ => c) = U.std c := U.snap_std c

universe u

/-- Sequence of ambient cones. -/
structure Tube where
  X : ℕ → Type u
  [metric : ∀ i, MetricSpace (X i)]
  [zero : ∀ i, Zero (X i)]
  [cat : ∀ i, CAT0Cone (X i)]
  [complete : ∀ i, CompleteSpace (X i)]

attribute [instance] Tube.metric Tube.zero Tube.cat Tube.complete

@[ext]
structure Pt (T : Tube) where
  run : ∀ i, T.X i

variable {T : Tube} {x y x' y' z : Pt T} {I : Type*} [Fintype I]

instance : AddZeroClass (Pt T) where
  add x y := ⟨fun i => coneAdd (x.run i) (y.run i)⟩
  zero := ⟨fun _ => 0⟩
  zero_add _ := Pt.ext (funext fun _ => coneAdd_zero_left _)
  add_zero _ := Pt.ext (funext fun _ => coneAdd_zero _)

instance : AddCommMagma (Pt T) where
  add_comm _ _ := Pt.ext (funext fun _ => coneAdd_comm ..)

instance : SMul ℕ (Pt T) where
  smul n x := ⟨fun i => dilate n (x.run i)⟩

@[simp] theorem zero_run (i) : (0 : Pt T).run i = 0 := rfl
@[simp] theorem add_run (x y : Pt T) (i) :
    (x + y).run i = coneAdd (x.run i) (y.run i) := rfl
@[simp] theorem smul_run (n : ℕ) (x : Pt T) (i) :
    (n • x).run i = dilate n (x.run i) := rfl

@[simp] theorem one_pt (x : Pt T) : (1 : ℕ) • x = x := by ext; simp
@[simp] theorem zero_pt (x : Pt T) : (0 : ℕ) • x = 0 := by ext; simp

def bary (x : I → Pt T) : Pt T :=
  ⟨fun i => coneWeightedSum .univ (fun _ => 1) (fun a => (x a).run i)⟩

def sep (x y : Pt T) : H := U.cls fun i => dist (x.run i) (y.run i)

def Near (x y : Pt T) : Prop := Infinitesimal (sep x y)

def Bd (x : Pt T) : Prop := Limited (sep x 0)

/-- Snapped pairing. -/
def pr (x y : Pt T) : H := sn fun i => pairing (x.run i) (y.run i)

scoped infixl:68 " ⬝ " => pr

theorem sep_nonneg (x y : Pt T) : 0 ≤ sep x y := by
  unfold sep; ultra with i; exact dist_nonneg

@[simp] theorem sep_self (x : Pt T) : sep x x = 0 := by
  unfold sep; ultra with i; exact dist_self _

theorem sep_triangle (x y z : Pt T) : sep x z ≤ sep x y + sep y z := by
  unfold sep; ultra with i; exact dist_triangle ..

theorem sep_add (x y x' y' : Pt T) :
    sep (x + y) (x' + y') ≤ sep x x' + sep y y' := by
  unfold sep; ultra with i; exact dist_coneAdd_le ..

theorem sep_smul (n : ℕ) (x y : Pt T) : sep (n • x) (n • y) = n * sep x y := by
  unfold sep; ultra with i; exact dist_dilate _ _ (by positivity)

theorem bary_spec (x : I → Pt T) (i) :
    IsConeWeightedSum .univ (fun _ => 1) (fun a => (x a).run i) ((bary x).run i) :=
  isConeWeightedSum_coneWeightedSum (fun _ _ => zero_le_one) _

theorem bary_zero : bary (fun _ : I => (0 : Pt T)) = 0 := by
  ext i
  exact (bary_spec _ i).unique ⟨by simp, by simp, by simp⟩

theorem sep_bary (x y : I → Pt T) :
    sep (bary x) (bary y) ≤ ∑ i, sep (x i) (y i) := by
  unfold sep
  ultra with n
  simpa using (bary_spec x n).dist_le (bary_spec y n)

@[refl, simp] theorem Near.refl (x : Pt T) : Near x x := by simp [Near]

theorem Near.rfl : Near x x := .refl _

@[symm] theorem Near.symm (h : Near x y) : Near y x := by
  simpa [Near, sep, dist_comm] using h

theorem Near.trans (h : Near x y) (k : Near y z) : Near x z :=
  (Infinitesimal.add h k).mono (leO_of_le (sep_nonneg ..) (sep_triangle ..))

theorem Near.add (h : Near x x') (k : Near y y') : Near (x + y) (x' + y') :=
  (Infinitesimal.add h k).mono (leO_of_le (sep_nonneg ..) (sep_add ..))

theorem Near.smul (h : Near x y) (n : ℕ) : Near (n • x) (n • y) := by
  rw [Near, sep_smul]
  exact (limited_natCast n).mul_infinitesimal h

theorem Near.bd (h : Near x y) (k : Bd y) : Bd x :=
  ((Infinitesimal.limited h).add k).of_le (sep_nonneg ..) (sep_triangle ..)

@[simp] theorem bd_zero : Bd (0 : Pt T) := by simp [Bd]

theorem Bd.add (h : Bd x) (k : Bd y) : Bd (x + y) :=
  (Limited.add h k).of_le (sep_nonneg ..) (by simpa using sep_add x y 0 0)

@[simp] theorem smul_pt_zero (n : ℕ) : n • (0 : Pt T) = 0 := by ext; simp

theorem Bd.smul (h : Bd x) (n : ℕ) : Bd (n • x) := by
  rw [Bd, ← smul_pt_zero n, sep_smul]
  exact (limited_natCast n).mul h

theorem near_bary {x y : I → Pt T} (h : ∀ i, Near (x i) (y i)) : Near (bary x) (bary y) := by
  refine Infinitesimal.mono ?_ (leO_of_le (sep_nonneg ..) (sep_bary ..))
  exact Finset.sum_induction _ _ (fun _ _ => Infinitesimal.add) infinitesimal_zero
    (fun i _ => h i)

theorem bd_bary {x : I → Pt T} (h : ∀ i, Bd (x i)) : Bd (bary x) := by
  rw [Bd, ← bary_zero (I := I)]
  refine Limited.of_le ?_ (sep_nonneg ..) (sep_bary ..)
  exact Finset.sum_induction _ _ (fun _ _ => Limited.add) limited_zero (fun i _ => h i)

theorem pr_comm (x y : Pt T) : x ⬝ y = y ⬝ x := by simp only [pr, pairing_comm]

@[simp] theorem pr_zero (x : Pt T) : x ⬝ 0 = 0 := by
  simp only [pr, zero_run, pairing_zero]
  exact map_zero _

@[simp] theorem zero_pr (x : Pt T) : 0 ⬝ x = 0 := by rw [pr_comm, pr_zero]

theorem add_self_pr (x y : Pt T) :
    (x + y) ⬝ (x + y) = x ⬝ x + y ⬝ y + 2 * (x ⬝ y) := by
  unfold pr
  rw [two_mul, ← map_add, ← map_add, ← map_add]
  congr 1
  funext i
  simp only [Pi.add_apply, add_run, pairing_coneAdd_self, two_mul]

theorem pr_sep (x y : Pt T) :
    U.snap (sep x y ^ 2) = x ⬝ x + y ⬝ y - 2 * (x ⬝ y) := by
  unfold sep pr sn
  change U.snap _ = U.snap _ + U.snap _ - 2 * U.snap _
  rw [two_mul, ← map_add, ← map_add, ← map_sub]
  congr 1
  ultra with i
  simp only [dist_sq_eq (x.run i) (y.run i), pairing_self, two_mul]

theorem pr_diag (x y : Pt T) : 2 * (x ⬝ y) ≤ x ⬝ x + y ⬝ y := by
  rw [← sub_nonneg, ← pr_sep]
  exact U.snap_nonneg (sq_nonneg _)

theorem near_iff : Near x y ↔ x ⬝ x + y ⬝ y ≤ 2 * (x ⬝ y) := by
  rw [← sub_nonpos, ← pr_sep, (show ∀ {a : H}, 0 ≤ a → (a ≤ 0 ↔ a = 0) from
    fun h => ⟨fun k => le_antisymm k h, Eq.le⟩) (U.snap_nonneg (sq_nonneg _)),
    U.snap_eq_zero]
  constructor
  · intro h; rw [sq]; exact Infinitesimal.mul h h
  · intro h
    rw [Near, Infinitesimal, ← not_leO]
    intro k
    exact not_infinitesimal_one (h.mono (by simpa using k.pow 2))

theorem pr_nonneg (x : Pt T) : 0 ≤ x ⬝ x := by simpa using pr_diag x 0

theorem add_pr (x y z : Pt T) :
    x ⬝ z + y ⬝ z ≤ (x + y) ⬝ z := by
  unfold pr
  rw [← map_add]
  exact sn_mono (fun i => pairing_coneAdd_ge ..)

theorem pr_add (x y z : Pt T) :
    x ⬝ y + x ⬝ z ≤ x ⬝ (y + z) := by
  rw [pr_comm x, pr_comm x, pr_comm x]
  exact add_pr ..

@[simp] theorem smul_pr (x y : Pt T) (n : ℕ) :
    (n • x) ⬝ y = n * (x ⬝ y) := by
  rw [← nsmul_eq_mul, pr, pr, ← map_nsmul]
  congr 1
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, smul_run, pairing_dilate _ _ (by positivity)]

@[simp] theorem pr_smul (x y : Pt T) (n : ℕ) :
    x ⬝ (n • y) = n * (x ⬝ y) := by rw [pr_comm, smul_pr, pr_comm]

theorem bary_pr (x : I → Pt T) (y : Pt T) :
    ∑ i, x i ⬝ y ≤ bary x ⬝ y := by
  unfold pr
  rw [← map_sum]
  apply sn_mono
  intro n
  simpa using (bary_spec x n).pairing_le (y.run n)

theorem pr_bary (x : Pt T) (y : I → Pt T) :
    ∑ i, x ⬝ y i ≤ x ⬝ bary y := by
  simp only [pr_comm x]
  exact bary_pr ..

theorem bary_self (x : I → Pt T) :
    ∑ i, x i ⬝ bary x = bary x ⬝ bary x := by
  unfold pr
  rw [← map_sum]
  congr 1
  funext n
  simpa using (bary_spec x n).eq

theorem Near.pr (h : Near x y) (hz : Bd z) : x ⬝ z = y ⬝ z := by
  apply U.snap_eq_snap.mpr
  apply (Infinitesimal.mul_limited h hz).mono
  apply leO_of_abs_le
  unfold sep
  ultra with i
  exact (abs_pairing_sub_le ..).trans (le_abs_self _)

theorem Near.pr' (h : Near x y) (hz : Bd z) : z ⬝ x = z ⬝ y := by
  rw [pr_comm, h.pr hz, pr_comm]

theorem Near.diag (h : Near x y) (hx : Bd x) : x ⬝ x = y ⬝ y :=
  (h.pr hx).trans (h.pr' (h.symm.bd hx))

theorem bd_iff : Bd x ↔ Limited (x ⬝ x) := by
  have e := pr_sep x 0
  simp only [pr_zero, add_zero, mul_zero, sub_zero] at e
  rw [← e]
  have h := (U.infinitesimal_sub_snap (sep x 0 ^ 2)).limited
  constructor
  · intro hx
    simpa using (Limited.pow hx 2).sub h
  · intro k
    have : Limited (sep x 0 ^ 2) := by simpa using h.add k
    exact (limited_one.add this).of_le (sep_nonneg ..) (by nlinarith [sq_nonneg (sep x 0 - 1 / 2)])

/-- A useful consequence of flatness in a CAT(0) cone,
here proved directly in the snapped pairing algebra. -/
theorem near_exchange (h : (x + y) ⬝ z = x ⬝ z + y ⬝ z) :
    Near (x + y + z) (x + z + y) := by
  -- Pair the first parenthesization with the second.
  have base := calc
    ((x ⬝ x + x ⬝ z) + x ⬝ y) + ((x + z) ⬝ y + y ⬝ y) +
      ((z ⬝ x + z ⬝ z) + z ⬝ y) ≤
        (x ⬝ (x + z + y) + y ⬝ (x + z + y)) + z ⬝ (x + z + y) := by
          rw [pr_comm (x + z) y]
          exact add_le_add (add_le_add
            ((add_le_add (pr_add ..) le_rfl).trans (pr_add ..)) (pr_add ..))
            ((add_le_add (pr_add ..) le_rfl).trans (pr_add ..))
    _ ≤ (x + y + z) ⬝ (x + z + y) :=
      (add_le_add (add_pr ..) le_rfl).trans (add_pr ..)
  rw [near_iff, add_self_pr, add_self_pr, add_self_pr, add_self_pr, h]
  rw [pr_comm z x, pr_comm z y] at base
  linear_combination 2 * base

theorem pr_exchange (hx : Bd x) (hy : Bd y) (hz : Bd z)
    (h : (x + y) ⬝ z = x ⬝ z + y ⬝ z) :
    (x + z) ⬝ y = x ⬝ y + z ⬝ y := by
  have e := (near_exchange h).diag ((hx.add hy).add hz)
  simp only [add_self_pr, h] at e
  rw [pr_comm z y]
  linear_combination -e / 2

/-- Grading between tubes. -/
structure Beam (T S : Tube) where
  toFun : Pt T → Pt S
  diag (x : Pt T) : toFun x ⬝ toFun x = x ⬝ x
  gain (x y : Pt T) : x ⬝ y ≤ toFun x ⬝ toFun y

variable {S R : Tube}

instance : CoeFun (Beam T S) (fun _ => Pt T → Pt S) := ⟨Beam.toFun⟩

def Beam.id (T : Tube) : Beam T T := ⟨_root_.id, fun _ => rfl, fun _ _ => le_rfl⟩

def Beam.comp (f : Beam S R) (g : Beam T S) : Beam T R where
  toFun x := f (g x)
  diag x := (f.diag _).trans (g.diag x)
  gain x y := (g.gain x y).trans (f.gain ..)

theorem Bd.map (h : Bd x) (g : Beam T S) : Bd (g x) := by rwa [bd_iff, g.diag, ← bd_iff]

theorem Near.map (h : Near x y) (g : Beam T S) : Near (g x) (g y) := by
  rw [near_iff, g.diag, g.diag]
  linear_combination near_iff.mp h + 2 * g.gain x y

namespace Beam

variable (g : Beam T S)

theorem near_zero : Near (g 0) 0 := by simp [near_iff, g.diag]

theorem near_smul (x : Pt T) (n : ℕ) : Near (g (n • x)) (n • g x) := by
  rw [near_iff, g.diag]
  simp only [pr_smul, smul_pr, g.diag]
  have h := g.gain (n • x) x
  rw [smul_pr] at h
  linear_combination 2 * (n : H) * h

theorem gain_to (hx : Bd x) {p : Pt S} (hp : Near (g y) p) : x ⬝ y ≤ g x ⬝ p :=
  (g.gain ..).trans_eq (hp.pr' (hx.map g))

theorem near_add (h : g x ⬝ g y = x ⬝ y) : Near (g (x + y)) (g x + g y) := by
  rw [near_iff, g.diag, add_self_pr, add_self_pr, g.diag, g.diag, h]
  linear_combination 2 * (pr_add (g (x + y)) (g x) (g y) + g.gain (x + y) x +
    g.gain (x + y) y + add_pr x y x + add_pr x y y + pr_comm x y)

end Beam

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
