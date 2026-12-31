module

public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorLine
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.RegMul

/-!
# A slice and its parallel plot

A slice around an anchor consists of "kept" sets (later: named
points). A plot depicts an entropy World in the stage, with range precisely
the kept parallel points. The temperature translations are glides along
the anchor line. We construct one separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}

/-- Closed subsystem containing the anchor. -/
structure Slice (a : S.Anchor K) where
  keep (p : RefSite V) {A : Lab K} : S.sys p (a.reg.row A) → Prop
  closed (p A) : IsClosed {x : S.sys p (a.reg.row A) | keep p x}
  convex (p A) : GeoConvex {x : S.sys p (a.reg.row A) | keep p x}
  centered {p A} {x : S.sys p (a.reg.row A)} : keep p x → (S.sys p).Centered x
  orbit (p A t) : keep p (a.orbit p A t)
  act {p} {A B : Lab K} (e : Gate A B) {x} :
    keep p x → keep p ((S.sys p).act (a.reg.iso e) x)
  prod {p} {A B : Lab K} {x : S.sys p (a.reg.row A)} {y : S.sys p (a.reg.row B)} :
    keep p x → keep p y → keep p (A := A.prod B) ((S.sys p).regMul a.reg x y)
  dilate {A} {x : S.G (a.reg.row A)} (t : ℝ) : keep .gen x → keep .gen (dilate t x)
  sun (p) {A} {x : S.G (a.reg.row A)} : keep .gen x → keep p (S.sun p x)

variable {a : S.Anchor K}

/-- Entropy geometry of parallel points in a slice. -/
structure Plot (R : Slice a) where
  W : World K V
  wt : W.wt = n
  rate (p A) : (W.geo p).rate A = a.rate A
  map (p) {A : Lab K} : State (W.geo p) A → S.sys p (a.reg.row A)
  range (p A) : Set.range (map p (A := A)) = {x | R.keep p x ∧ a.Parallel p x}

  dist_map (p) {A} (x y : State (W.geo p) A) : dist (map p x) (map p y) = dist x y
  map_zero (p A) : map p (0 : State (W.geo p) A) = 0
  map_push (p) {A B : Lab K} (e : Gate A B) (x) :
    map p (push e x) = (S.sys p).act (a.reg.iso e) (map p x)
  map_tens (p) {A B} (x : State (W.geo p) A) (y : State (W.geo p) B) :
    map p (x ⊗ₑ y) = (S.sys p).regMul a.reg (map p x) (map p y)
  map_warm (p) {A} (x : State (W.geo p) A) (t) :
    map p (warm x t) = a.glide p (map p x) t
  lon_map (p) {A} (x : State (W.geo p) A) : a.lon p (map p x) = lon x
  map_sunAt (p) {A} (x : State W.gen A) : map p (W.sunAt p x) = S.sun p (map .gen x)
  h_map {A} (x : State W.gen A) : S.ht.h (map .gen x) = W.height x

namespace Plot

variable {R : Slice a} (M : Plot R) (p : RefSite V) {A : Lab K}

theorem mem_range {x : S.sys p (a.reg.row A)} :
    x ∈ Set.range (M.map p) ↔ R.keep p x ∧ a.Parallel p x := by
  rw [M.range]
  rfl

theorem keep (x : State (M.W.geo p) A) : R.keep p (M.map p x) :=
  ((M.mem_range p).mp ⟨x, rfl⟩).1

theorem centered (x : State (M.W.geo p) A) : (S.sys p).Centered (M.map p x) :=
  R.centered (M.keep p x)

theorem parallel (x : State (M.W.geo p) A) : a.Parallel p (M.map p x) :=
  ((M.mem_range p).mp ⟨x, rfl⟩).2

theorem map_anchor (A) (t) :
    M.map p (anchor (M.W.geo p) A t) = a.orbit p A t := by
  rw [anchor, M.map_warm, M.map_zero, a.glide_origin]

theorem norm_map (x : State (M.W.geo p) A) : dist (M.map p x) 0 = dist x 0 := by
  rw [← M.map_zero p A, M.dist_map]

theorem isometry (A) : Isometry (M.map p (A := A)) :=
  .of_dist_eq (M.dist_map p)

theorem injective : Function.Injective (M.map p (A := A)) :=
  (M.isometry p A).injective

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage
