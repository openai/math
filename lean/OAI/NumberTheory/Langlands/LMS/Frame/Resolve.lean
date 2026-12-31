module

public import OAI.NumberTheory.Langlands.LMS.Frame.StampFinal
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.Geometry.Langlands.CAT0Products
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination

/-!
# Quantitative swap criterion by projection

Minimize the splitting error in arbitrary spectator frames.
The scalar infimum is attained: go to common frames for a minimizing
sequence, project there to a fixed closed convex image.
Uniqueness in doubled frames forces both factors to be spectator-invariant
and hence, under deletion, to descend.

Finally take frames which cross-pair the two tensor copies and compare
with an entangled competitor, using projection and quadrilateral
inequalities to bound splitting error by swap defect.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.Frame.Resolve

open Geometry.Langlands Langlands

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C}
  {A B D E : Row C}

def cost (x : S (A * B)) (y : S (A * D)) (z : S (B * E)) : ℝ :=
  dist (pad (D * E) x) (weave y z)

def costs (x : S (A * B)) : Set ℝ :=
  {r | ∃ D E, ∃ y : S (A * D), ∃ z : S (B * E), S.Centered y ∧ S.Centered z ∧ cost x y z = r}

theorem low (x : S (A * B)) : BddBelow (costs x) :=
  ⟨0, by rintro _ ⟨_,_,_,_,_,_,rfl⟩; exact dist_nonneg⟩

structure Best (x : S (A * B)) (y : S (A * D)) (z : S (B * E)) : Prop where
  left : S.Centered y
  right : S.Centered z
  le : cost x y z ≤ sInf (costs x)

section

variable [Rules S] (x : S (A * B)) (y : S (A * D)) (z : S (B * E)) {D' E' : Row C}

theorem rename_cost (e : D.Iso D') (f : E.Iso E') :
    cost x (rename e y) (rename f z) = cost x y z := by
  rw [cost, cost, ← Rules.rename_weave, ← rename_pad x (e.mul f), (rename_iso _ _).dist_eq]

theorem more_cost (D' E' : Row C) :
    cost x (more D' y) (more E' z) = cost x y z := by
  rw [cost, cost, ← (rename_iso _ (.four ..)).dist_eq, ← Rules.more_weave, rename_pad,
    ← more_pad x (D * E), (more_iso _ _ _).dist_eq]

theorem again_cost (D' E' : Row C) :
    cost x (again D' y) (again E' z) = cost x y z := by
  rw [again, again, rename_cost, more_cost]

theorem pad_cost (y : S A) (z : S B) (D E : Row C) :
    cost x (pad D y) (pad E z) = dist x (S.mul y z) := by
  rw [cost, Rules.weave_pad, (pad_iso _ _).dist_eq]

theorem pad_cen (x : S A) (D : Row C) : S.Centered (pad D x) ↔ S.Centered x := by
  have e : dist (pad D x) 0 = dist x 0 := by
    rw [← pad_zero A D, (pad_iso _ _).dist_eq]
  have f := Rules.weave_pad D D x x
  unfold weave at f
  unfold LMS.Centered
  rw [e, ← S.dist_act (.four ..), f, S.act_zero, ← pad_zero (A * A), (pad_iso _ _).dist_eq]

end

variable (S) (A B D E) in
def plate : Set (S ((A * B) * (D * E))) :=
  {p | ∃ y z, S.Centered y ∧ S.Centered z ∧ weave y z = p}

variable [CenterAPI.{u}]
variable {x : S (A * B)} {y y' : S (A * D)} {z z' : S (B * E)}

theorem more_cen (h : S.Centered y) (E : Row C) : S.Centered (more E y) :=
  (cen S).act _ ((cen S).mul h (cen S).zero)

theorem rename_cen (h : S.Centered y) (e : D.Iso E) : S.Centered (rename e y) :=
  (cen S).act _ h

theorem weave_dist (hy : S.Centered y) (hy' : S.Centered y')
    (hz : S.Centered z) (hz' : S.Centered z') :
    dist (weave y z) (weave y' z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  rw [weave, weave, S.dist_act]
  exact (cen S).dist_mul_sq hy hy' hz hz'

variable (S) (A B D E) in
theorem plate_geo :
    GeoConvex (plate S A B D E) ∧ IsComplete (plate S A B D E) := by
  let K (W : Row C) := {x : S W | S.Centered x}
  let cat (W) : CAT0 (K W) := ((cen S).convex W).cat
  let cp (W) : CompleteSpace (K W) := ((cen S).closed W).completeSpace_coe
  let f (p : WithLp 2 (K (A * D) × K (B * E))) := weave p.ofLp.1.1 p.ofLp.2.1
  have iso : Isometry f := by
    refine Isometry.of_dist_eq fun p q => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_prodLp]
    exact weave_dist p.ofLp.1.2 q.ofLp.1.2 p.ofLp.2.2 q.ofLp.2.2
  have eq : plate S A B D E = Set.range f := by
    ext
    constructor
    · rintro ⟨y,z,hy,hz,rfl⟩
      exact ⟨WithLp.toLp 2 (⟨y,hy⟩, ⟨z,hz⟩),rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,_,p.ofLp.1.2,p.ofLp.2.2,rfl⟩
  rw [eq]
  exact ⟨iso.geoConvex_range, iso.isClosedEmbedding.isClosed_range.isComplete⟩

theorem Best.proj (h : Best x y z) :
    IsGeoProj (plate S A B D E) (pad (D * E) x) (weave y z) := by
  refine isGeoProj_of_min (plate_geo ..).1 ⟨y,z,h.left,h.right,rfl⟩ ?_
  rintro _ ⟨y',z',a,b,rfl⟩
  exact h.le.trans (csInf_le (low x) ⟨D,E,y',z',a,b,rfl⟩)

theorem Best.unique (h : Best x y z) (k : Best x y' z') : y = y' ∧ z = z' := by
  have e := weave_dist h.left k.left h.right k.right
  rw [h.proj.unique k.proj, dist_self, zero_pow (by decide)] at e
  simpa only [sq_eq_zero_iff, dist_eq_zero] using
    (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e.symm

variable [Rules S]

theorem attained (v : HasSpectators C) (x : S (A * B)) :
    ∃ D E, ∃ y : S (A * D), ∃ z : S (B * E), Best x y z := by
  have ne : (costs x).Nonempty :=
    ⟨_,1,1,0,0,(cen S).zero,(cen S).zero,rfl⟩
  obtain ⟨u,_,t,p⟩ := exists_seq_tendsto_sInf ne (low x)
  choose D' E' y' z' h using p
  obtain ⟨D,d⟩ := v D'
  obtain ⟨E,e⟩ := v E'
  have ne : (plate S A B D E).Nonempty := ⟨_,0,0,(cen S).zero,(cen S).zero,rfl⟩
  obtain ⟨cv,cm⟩ := plate_geo S A B D E
  have q := cv.isGeoProj cm ne (pad (D * E) x)
  obtain ⟨y,z,hy,hz,g⟩ := q.mem
  rw [← g] at q
  refine ⟨D,E,y,z,hy,hz,ge_of_tendsto' t fun n => ?_⟩
  obtain ⟨a,b,r⟩ := h n
  obtain ⟨F,⟨i⟩⟩ := d n
  obtain ⟨G,⟨j⟩⟩ := e n
  rw [← r, ← more_cost x (y' n) (z' n) F G, ← rename_cost x _ _ i j]
  exact q.min ⟨_,_,rename_cen (more_cen a F) i, rename_cen (more_cen b G) j, rfl⟩

theorem Best.invariant (h : Best x y z) : Match y y ∧ Match z z := by
  have a : Best x (more D y) (more E z) :=
    ⟨more_cen h.left D, more_cen h.right E, by rw [more_cost]; exact h.le⟩
  have b : Best x (again D y) (again E z) :=
    ⟨rename_cen a.left _, rename_cen a.right _, by rw [again_cost]; exact h.le⟩
  exact a.unique b

theorem descended (v : HasSpectators C) (d : Deletes S) (x : S (A * B)) :
    ∃ y : S A, ∃ z : S B, S.Centered y ∧ S.Centered z ∧
      ∀ D E, Best x (pad D y) (pad E z) := by
  obtain ⟨D,E,y,z,h⟩ := attained v x
  obtain ⟨p,rfl⟩ := d y h.invariant.1
  obtain ⟨q,rfl⟩ := d z h.invariant.2
  have hp := (pad_cen p D).mp h.left
  have hq := (pad_cen q E).mp h.right
  exact ⟨p,q,hp,hq,fun D E => ⟨(pad_cen ..).mpr hp, (pad_cen ..).mpr hq,
    by rw [pad_cost]; simpa only [pad_cost] using h.le⟩⟩

/-- Obtuse-angle estimate against the crossed splitting. -/
theorem obtuse {p : S A} {q : S B} (hx : S.Centered x)
    (h : Best x (pad B p) (pad A q)) :
    let r := S.mul p q
    let w := S.act (.swapLeft A B) (S.mul x x)
    dist x r ^ 2 + dist (pad (A * B) r) w ^ 2 ≤ dist (pad (A * B) x) w ^ 2 := by
  dsimp only
  have t := h.proj.obtuse (weave x (S.act (.mulComm ..) x))
    ⟨_,_,hx,(cen S).act _ hx,rfl⟩
  rw [Rules.weave_pad, (pad_iso _ _).dist_eq] at t
  rw [← Rules.entangle x, ← rename_pad x (.mulComm B A),
    ← rename_pad (S.mul p q) (.mulComm B A), (rename_iso _ _).dist_eq, (rename_iso _ _).dist_eq]
  exact t

theorem swap (v : HasSpectators C) (d : Deletes S) : S.Swap := by
  intro A B x hx
  obtain ⟨p,q,hp,hq,h⟩ := descended v d x
  refine ⟨p,q,hp,hq,?_⟩
  let r := S.mul p q
  let w := S.act (.swapLeft A B) (S.mul x x)
  have a : dist x r ^ 2 + dist (pad (A * B) r) w ^ 2 ≤ dist (pad (A * B) x) w ^ 2 :=
    obtuse hx (h B A)
  have b := CAT0.quadrilateral (pad (A * B) x) (pad (A * B) r) (S.mul x x) w
  have hr : S.Centered r := (cen S).mul hp hq
  rw [(pad_iso _ _).dist_eq, pad, pad, S.dist_mul_right,
    (cen S).dist_mul_sq hr hx (cen S).zero hx, dist_comm r x] at b
  change dist x r ≤ dist (S.mul x x) w
  rcases (dist_nonneg (x := x) (y := r)).eq_or_lt with eq | pos
  · rw [← eq]; exact dist_nonneg
  · unfold pad at a
    apply le_of_mul_le_mul_left _ pos
    linear_combination (a + b) / 2

end OAI.NumberTheory.Langlands.LMS.Frame.Resolve
