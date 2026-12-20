module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Labels

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

variable {P : Type*} [Lattice P] [Zero P] [Kit P] {f g : Label}

/-- Linearity on PL labels. -/
structure LL (L : Label → ℝ) : Prop where
  add {f g : Label} : PL f → PL g → L (fun z => f z + g z) = L f + L g
  scale {f : Label} : PL f → ∀ a : ℝ, L (fun z => a*f z) = a * L f

namespace LL

variable {L M : Label → ℝ} (h : LL L)

include h

lemma zero : L (fun _ => 0) = 0 := by simpa using h.scale PL.first 0
lemma neg (p : PL f) : L (fun z => -f z) = -L f := by simpa using h.scale p (-1)
lemma sub (p : PL f) (q : PL g) :
    L (fun z => f z - g z) = L f - L g := by
  simp only [sub_eq_add_neg,h.add p q.neg,h.neg q]

lemma sort (p : PL f) (q : PL g) :
    L (fun z => min (f z) (g z)) + L (fun z => max (f z) (g z)) = L f + L g := by
  simp only [← h.add (p.inf q) (p.sup q),min_add_max,h.add p q]

lemma plus (k : LL M) : LL (fun f => L f + M f) where
  add p q := by rw [h.add p q,k.add p q]; ring
  scale p a := by rw [h.scale p,k.scale p]; ring

lemma minus (k : LL M) : LL (fun f => L f - M f) where
  add p q := by rw [h.add p q,k.add p q]; ring
  scale p a := by rw [h.scale p,k.scale p]; ring

lemma times (a : ℝ) : LL (fun f => a*L f) where
  add p q := by rw [h.add p q]; ring
  scale p b := by rw [h.scale p]; ring

lemma congr (e : ∀ {f}, PL f → M f = L f) : LL M where
  add p q := by rw [e (p.add q),e p,e q,h.add p q]
  scale p a := by rw [e (p.scale _),e p,h.scale p]

end LL

lemma Plane.ll_tr (A : Plane P) : LL (fun f => tr (A.render f)) :=
  ⟨A.tr_add,A.tr_scale⟩

/-- A support functional. -/
structure Tilt (b : P → ℝ) : Prop where
  zero : b 0 = 0
  conc (x y : P) {t} : UnitSeg t →
    (1-t)*b x + t*b y ≤ b (seg x y t)
  modular (x y : P) :
    b x + b y ≤ b (x ⊓ y) + b (x ⊔ y)

/-- Linear response on a plane. -/
abbrev Plane.Active (A : Plane P) (b : P → ℝ) : Prop := LL (fun f => b (A.render f))

namespace Tilt
variable {b : P → ℝ} (h : Tilt b) (A : Plane P)
include h

lemma lower (p : PL f) (q : PL g) {t} (ht : UnitSeg t) :
    (1-t)*b (A.render f) + t*b (A.render g) ≤
      b (A.render (fun z => (1-t)*f z + t*g z)) := by
  rw [A.render_seg p q ht]
  exact h.conc _ _ ht

lemma even_bound (p : PL f) :
    b (A.render f) + b (A.render (fun z => -f z)) ≤ 0 := by
  have k := h.lower A p p.neg half
  rw [show (fun z => (1-1/2)*f z + 1/2*(-f z))=(fun _ => 0) by funext; ring,
    A.render_zero,h.zero] at k
  linear_combination 2*k

lemma eq_linear {L : Label → ℝ} (lin : LL L) (bound : ∀ {f}, PL f → L f ≤ b (A.render f))
    (p : PL f) : b (A.render f) = L f := by
  refine le_antisymm ?_ (bound p)
  have k := bound p.neg
  rw [lin.neg p] at k
  linear_combination k + h.even_bound A p

lemma active_of_odd
    (odd : ∀ {f}, PL f → 0 ≤ b (A.render f) + b (A.render (fun z => -f z))) :
    A.Active b := by
  have sy {f} (p : PL f) :
      b (A.render (fun z => -f z)) = -b (A.render f) := by
    linarith only [odd p,h.even_bound A p]
  have sc {f} (p : PL f) (a : ℝ) :
      b (A.render (fun z => a*f z)) = a*b (A.render f) := by
    simpa only [one_mul] using ray_linear (f := fun t => b (A.render (fun z => t*f z)))
      (by simp [h.zero])
      (fun x y t ht => by
        simpa only [add_mul,mul_assoc] using h.lower A (p.scale x) (p.scale y) ht)
      (fun x => by rw [show (fun z => -x*f z) = (fun z => -(x*f z)) by simp]
                   exact odd (p.scale _))
      a

  refine ⟨?_,sc⟩
  have aux {f g} (p : PL f) (q : PL g) :
      b (A.render f) + b (A.render g) ≤ b (A.render (fun z => f z + g z)) := by
    have k := h.lower A p q half
    rw [show (fun z => (1-1/2)*f z + 1/2*g z) = (fun z => 1/2*(f z+g z)) by funext; ring,
      sc (p.add q)] at k
    linear_combination 2*k
  intro f g p q
  refine le_antisymm ?_ (aux p q)
  have k := aux p.neg q.neg
  rw [show (fun z => -f z + -g z) = (fun z => -(f z+g z)) by funext; ring,
    sy p, sy q, sy (p.add q)] at k
  linear_combination k

lemma sort_bound (p : PL f) (q : PL g) :
    b (A.render f) + b (A.render g) ≤
      b (A.render (fun z => min (f z) (g z))) + b (A.render (fun z => max (f z) (g z))) := by
  rw [A.render_inf p q,A.render_sup p q]
  exact h.modular ..

lemma active_of_aff
    (odd : ∀ v c, 0 ≤ b (shift (A.base v) c) + b (shift (A.base (-v)) (-c))) :
    A.Active b := by
  apply h.active_of_odd
  intro f p
  induction p with
  | aff x y c =>
    rw [show (fun z : Phase => -(x*z.1+y*z.2+c)) =
          (fun z => -x*z.1 + (-y)*z.2 + -c) by funext; ring,
      A.render_aff,A.render_aff]
    exact odd _ _
  | sup p q i j =>
    have k := h.sort_bound A p.neg q.neg
    simp only [min_neg_neg,max_neg_neg] at k
    linear_combination i+j+k+h.sort_bound A p q+h.even_bound A (p.inf q)
  | inf p q i j =>
    have k := h.sort_bound A p.neg q.neg
    simp only [min_neg_neg,max_neg_neg] at k
    linear_combination i+j+k+h.sort_bound A p q+h.even_bound A (p.sup q)

lemma active_of_axes
    (x : ∀ t, 0 ≤ b (A.base (t,0)) + b (A.base (-t,0)))
    (y : ∀ t, 0 ≤ b (A.base (0,t)) + b (A.base (0,-t)))
    (c : ∀ t, 0 ≤ b (shift 0 t) + b (shift 0 (-t))) :
    A.Active b := by
  apply h.active_of_aff
  rintro ⟨s,t⟩ u

  have k (s t u : ℝ) :
      (b (A.base (4*s,0))+b (A.base (0,4*t)))/4 + b (shift 0 (2*u))/2 ≤
        b (shift (A.base (s,t)) u) := by
    have m := h.lower A (PL.dir (4*s) 0) (PL.dir 0 (4*t)) half
    have ma : (fun z : Phase => (1-1/2)*(4*s*z.1+0*z.2)+1/2*(0*z.1+4*t*z.2)) =
        (fun z => 2*s*z.1+2*t*z.2) := by funext; ring
    rw [ma,A.render_dir,A.render_dir,A.render_dir] at m
    have n := h.lower A (PL.dir (2*s) (2*t)) (PL.const (2*u)) half
    have na : (fun z : Phase => (1-1/2)*(2*s*z.1+2*t*z.2)+1/2*(2*u)) =
        (fun z => s*z.1+t*z.2+u) := by funext; ring
    rw [na,A.render_dir,A.render_const,A.render_aff] at n
    linear_combination m/2+n
  have ks := k (-s) (-t) (-u)
  simp only [mul_neg] at ks
  change 0 ≤ _ + b (shift (A.base (-s,-t)) (-u))
  linear_combination k s t u + ks + x (4*s)/4 + y (4*t)/4 + c (2*u)/2

end Tilt
end OAI.NumberTheory.RankCircuits.Velo
