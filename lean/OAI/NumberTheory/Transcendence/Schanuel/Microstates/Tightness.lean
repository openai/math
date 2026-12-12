module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Ultralimit
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Tight states

These ultralimit points admit eventually capped representatives with
vanishing displacement in both tail tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

namespace Microstates
open StateSpace

/-- Radii through which to look for leakage. -/
def Probe (t : ℕ → ℕ) : Prop :=
  Tendsto t filt atTop ∧ ∀ n, t n ≤ n

variable (d : Microstates) {n : ℕ} {ι : Type} [Finite ι]

def lowTest (t : ℕ) (x : d.A (Board n ι)) : ℝ :=
  displacement (tiny n t ι) (d.cold _) x

def highTest (t : ℕ) (x : d.A (Board n ι)) : ℝ :=
  displacement (coarse n t ι) x (d.hot _)

abbrev Capped {X : Type} [AddCommGroup X] : d.A X → Prop :=
  Caps d.lo d.hi

structure Tight (f : d.Series ι) : Prop where
  low {t} (ht : Probe t) : Tendsto (fun n => d.lowTest (t n) (f n)) filt (𝓝 0)
  high {t} (ht : Probe t) : Tendsto (fun n => d.highTest (t n) (f n)) filt (𝓝 0)

structure Fine (f : d.Series ι) : Prop where
  near : UL.Near u f (d.step ι)
  caps : ∀ᶠ n in filt, d.Capped (f n)
  tight : d.Tight f

def tightSet (ι : Type) [Finite ι] : Set (d.Ambient ι) :=
  {x | ∃ f, UL.Lim f x ∧ d.Fine f}

def Pad (ι : Type) [Finite ι] := ↥(d.tightSet ι)

instance : MetricSpace (d.Pad ι) := inferInstanceAs (MetricSpace ↥(d.tightSet ι))

variable {d}

namespace Pad

def val (x : d.Pad ι) : d.Ambient ι := x.1

lemma isometry_val : Isometry (val (d := d) (ι := ι)) :=
  isometry_subtype_coe

@[ext]
lemma ext {x y : d.Pad ι} (h : x.val = y.val) : x = y := isometry_val.injective h

@[simp] lemma dist_val (x y : d.Pad ι) : dist x.val y.val = dist x y := rfl

@[fun_prop] lemma continuous_val : Continuous (val (d := d) (ι := ι)) :=
  isometry_val.continuous

end Pad

/-- Representation in the ambient UL only (doesn't require `Fine`).
Implemented in terms of `UL.Lim`; methods such as `.eq_iff`, `.congr`,
`.congr_dist`, `.dist` also work here. -/
abbrev Realizes (f : d.Series ι) (x : d.Pad ι) : Prop :=
  UL.Lim f x.val

lemma Realizes.unique {f : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes f y) : x = y :=
  Pad.ext (UL.Lim.unique hx hy)

lemma Realizes.dist {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) :
    Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 (dist x y)) :=
  UL.Lim.dist hx hy

lemma Realizes.eq_iff {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) :
    x = y ↔ Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 0) :=
  Pad.isometry_val.injective.eq_iff.symm.trans (UL.Lim.eq_iff hx hy)

def Fine.pad {f : d.Series ι} (hf : d.Fine f) : d.Pad ι :=
  ⟨hf.near.pt, f, hf.near.lim_pt, hf⟩

lemma Fine.realizes {f : d.Series ι} (hf : d.Fine f) : Realizes f hf.pad := hf.near.lim_pt

namespace Pad

lemma exists_realizes (x : d.Pad ι) : ∃ f, Realizes f x ∧ d.Fine f := x.2

def rep (x : d.Pad ι) : d.Series ι := x.exists_realizes.choose

lemma realizes (x : d.Pad ι) : Realizes x.rep x := x.exists_realizes.choose_spec.1

lemma fine (x : d.Pad ι) : d.Fine x.rep := x.exists_realizes.choose_spec.2

end Pad

/-- Assembly interface: nonemptiness, even near each embedded capped state.
We include the nonempty corollary explicitly. -/
class Ready : Prop where
  nonempty_pad (d : Microstates) (ι : Type) [Finite ι] : Nonempty (d.Pad ι)
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Microstates) {ι : Type} [Finite ι] {n}
    (x : d.A (Board n ι)), d.Capped x →
    ∃ y : d.Pad ι, dist (d.embed x) y.val ≤ C * (d.hi - d.lo) * √(Nat.card ι)

attribute [instance] Ready.nonempty_pad

variable (d)

lemma lowTest_nonneg (t) (x : d.A (Board n ι)) : 0 ≤ d.lowTest t x := dist_nonneg

lemma highTest_nonneg (t) (x : d.A (Board n ι)) : 0 ≤ d.highTest t x := dist_nonneg

lemma lowTest_le (t) (x y : d.A (Board n ι)) :
    d.lowTest t x ≤ d.lowTest t y + 2 * dist x y := by
  unfold lowTest displacement
  refine (dist_triangle4 _ (run (shear (tiny n t ι)) (d.cold _ ⊠ y)) (d.cold _ ⊠ y) _).trans ?_
  rw [dist_run, dist_pack_left, dist_pack_left, dist_comm y x]
  exact le_of_eq (by ring)

lemma highTest_le (t) (x y : d.A (Board n ι)) :
    d.highTest t x ≤ d.highTest t y + 2 * dist x y := by
  unfold highTest displacement
  refine (dist_triangle4 _ (run (shear (coarse n t ι)) (y ⊠ d.hot _)) (y ⊠ d.hot _) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm y x]
  exact le_of_eq (by ring)

variable {d}

lemma Tight.congr_dist {f g : d.Series ι} (hf : d.Tight f)
    (h : Tendsto (fun n => dist (g n) (f n)) filt (𝓝 0)) : d.Tight g where
  low {_} ht := squeeze_zero (fun _ => lowTest_nonneg ..)
    (fun n => lowTest_le d _ _ (f n))
    (by simpa using (hf.low ht).add (h.const_mul 2))
  high {_} ht := squeeze_zero (fun _ => highTest_nonneg ..)
    (fun n => highTest_le d _ _ (f n))
    (by simpa using (hf.high ht).add (h.const_mul 2))

lemma Realizes.tight {f : d.Series ι} {x : d.Pad ι} (hx : Realizes f x) : d.Tight f :=
  x.fine.tight.congr_dist ((hx.eq_iff x.realizes).mp rfl)

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
