module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Tilt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

variable {P : Type*} [Lattice P] [Zero P] [Kit P] {Q : Type*} [Lattice Q] [Zero Q] [Kit Q]
variable {f g : Label} {x y : P}

lemma D_seg_left (x y : P) {t} (ht : UnitSeg t) :
    D (seg x y t) x ≤ t^2 * D x y := by
  refine le_trans (cat _ _ _ ht) (le_of_eq ?_)
  rw [D_self,D_sym y x]
  ring
lemma D_seg_right (x y : P) {t} (ht : UnitSeg t) :
    D (seg x y t) y ≤ (1-t)^2 * D x y := by
  refine le_trans (cat _ _ _ ht) (le_of_eq ?_)
  rw [D_self]
  ring

lemma D_chain {z : P} (h : x ≤ y) (k : y ≤ z) :
    D x y + D y z ≤ D x z := by
  have m := sorting x y z y
  rwa [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr k,
    sup_eq_left.mpr k,D_self,add_zero] at m

/-- Order-preserving contraction. -/
structure Shrinks (T : P → Q) : Prop where
  mono : Monotone T
  bound (x y : P) : D (T x) (T y) ≤ D x y

namespace Shrinks
variable {T : P → Q} (h : Shrinks T)
include h

lemma map_sup (e : D (T x) (T y) = D x y) : T (x ⊔ y) = T x ⊔ T y := by
  have k : T x ⊔ T y ≤ T (x ⊔ y) := sup_le (h.mono le_sup_left) (h.mono le_sup_right)

  symm
  apply eq_of_D
  have l := (D_chain le_sup_left k).trans (h.bound ..)
  have r := (D_chain le_sup_right k).trans (h.bound ..)
  rw [D_sym (T y), D_sym y] at r
  linear_combination (l+r+D_top x y-D_top (T x) (T y)-e)/2

lemma map_inf (e : D (T x) (T y) = D x y) : T (x ⊓ y) = T x ⊓ T y := by
  have k : T (x ⊓ y) ≤ T x ⊓ T y := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  apply eq_of_D
  have l := (D_chain k inf_le_left).trans (h.bound ..)
  have r := (D_chain k inf_le_right).trans (h.bound ..)
  rw [D_sym _ (T x), D_sym _ x] at l
  linear_combination (l+r+D_bot x y-D_bot (T x) (T y)-e)/2

lemma map_seg (e : D (T x) (T y) = D x y) {t} (ht : UnitSeg t) :
    T (seg x y t) = seg (T x) (T y) t := by
  symm
  apply eq_of_D
  refine le_trans (cat _ _ _ ht) ?_
  rw [D_sym (T x), D_sym (T y), e]
  have l := mul_le_mul_of_nonneg_left ((h.bound ..).trans (D_seg_left x y ht)) ht.compl.1
  have r := mul_le_mul_of_nonneg_left ((h.bound ..).trans (D_seg_right x y ht)) ht.1
  linear_combination l+r

end Shrinks

/-- Pushes tangent points with fixed displacement governed by a tilt. -/
structure Push (b : P → ℝ) (T : P → P) (K : ℝ) : Prop extends Shrinks T where
  fixed (x : P) : D (T x) x = K
  upper (x y : P) : D (T x) y ≤ D x y + K + 2*(b x - b y)

namespace Push
variable {A : Plane P} {b : P → ℝ} {T : P → P} {K : ℝ}
  (h : Push b T K) (k : A.Active b)
include h k

omit k in
lemma exact_of_mid {y z : P} (x : P) (e : seg y z (1/2) = x)
    (lin : b y + b z = 2*b x) :
    D (T x) y = D x y + K + 2*(b x - b y) := by
  refine le_antisymm (h.upper ..) ?_
  have l := D_seg_left y z half
  have r := D_seg_right y z half
  rw [e] at l r
  have a := cat y z (T x) half
  rw [e, D_sym _ (T x), h.fixed, D_sym y (T x), D_sym z (T x)] at a
  linear_combination l+r+2*a+h.upper x z-2*lin

lemma D_render (p : PL f) (q : PL g) :
    D (T (A.render f)) (A.render g) =
      D (A.render f) (A.render g) + K + 2*(b (A.render f) - b (A.render g)) := by
  refine h.exact_of_mid (z := A.render (fun z => 2*f z-g z)) _ ?_ ?_
  · rw [← A.render_seg q ((p.scale 2).sub q) half]
    congr 1
    funext z; ring
  · linear_combination k.sub (p.scale 2) q + k.scale p 2

lemma sharp (p : PL f) (q : PL g) :
    D (T (A.render f)) (T (A.render g)) = D (A.render f) (A.render g) := by
  refine le_antisymm (h.bound ..) ?_
  have r := D_quad (T (A.render f)) (A.render g) (T (A.render g)) (A.render f)
  rw [h.D_render k p q,h.D_render k q p,D_sym (A.render g) (T _),
    D_sym (A.render g) (A.render f),h.fixed,h.fixed] at r
  linear_combination r

lemma sup (p : PL f) (q : PL g) :
    T (A.render (fun z => max (f z) (g z))) = T (A.render f) ⊔ T (A.render g) := by
  rw [A.render_sup p q,h.toShrinks.map_sup (h.sharp k p q)]
lemma inf (p : PL f) (q : PL g) :
    T (A.render (fun z => min (f z) (g z))) = T (A.render f) ⊓ T (A.render g) := by
  rw [A.render_inf p q,h.toShrinks.map_inf (h.sharp k p q)]

lemma chord (p : PL f) (q : PL g) {t} (ht : UnitSeg t) :
    T (A.render (fun z => (1-t)*f z + t*g z)) =
      seg (T (A.render f)) (T (A.render g)) t := by
  rw [A.render_seg p q ht,h.toShrinks.map_seg (h.sharp k p q) ht]

end Push
end OAI.NumberTheory.RankCircuits.Velo
