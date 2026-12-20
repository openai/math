module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Tilt
public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Distance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

variable {P : Type*} [Lattice P] [Zero P] [Kit P] {Q : Type*} [Lattice Q] [Zero Q] [Kit Q]

lemma eq_of_trace {x y : P} (h : x ≤ y) (k : tr x = tr y) : x = y :=
  by_contra fun n => (tr_strict (lt_of_le_of_ne h n)).ne k

lemma tr_sort (x y : P) : tr (x ⊓ y) + tr (x ⊔ y) = tr x + tr y := by
  let d := tr x + tr y - (tr (x ⊓ y) + tr (x ⊔ y))
  let k := D 0 x + D 0 y - (D 0 (x ⊓ y) + D 0 (x ⊔ y))
  have b (t : ℝ) : t*d ≤ k := by
    have m := sorting (shift 0 (t/2)) (shift 0 (t/2)) x y
    rw [inf_idem,sup_idem,D_shift,D_shift,D_shift,D_shift] at m
    unfold d k
    linear_combination m
  symm
  apply sub_eq_zero.mp
  change d = 0
  by_contra n
  have m := b ((k+1)/d)
  rw [div_mul_cancel₀ _ n] at m
  linarith

/-- PL-lattice renderer, e.g. projected through a quotient. -/
structure Chart (R : Label → P) : Prop where
  zero : R (fun _ => 0) = 0
  shifted {f} : PL f → ∀ c : ℝ, R (fun z => f z + c) = shift (R f) c
  sup {f g} : PL f → PL g → R (fun z => max (f z) (g z)) = R f ⊔ R g

  inf {f g} : PL f → PL g → R (fun z => min (f z) (g z)) = R f ⊓ R g

lemma Plane.chart (A : Plane P) : Chart A.render :=
  ⟨A.render_zero,A.render_shift,A.render_sup,A.render_inf⟩

namespace Chart

variable {R : Label → P} {S : Label → Q} {f g : Label}

lemma of_sort (zero : R (fun _ => 0) = 0)
    (unit : ∀ {f}, PL f → ∀ c, R (fun z => f z + c) = shift (R f) c)
    (lin : LL (fun f => tr (R f)))
    (mono : ∀ {f g}, PL f → PL g → f ≤ g → R f ≤ R g)
    (half : ∀ {f g}, PL f → PL g →
      R (fun z => max (f z) (g z)) = R f ⊔ R g ∨
      R (fun z => min (f z) (g z)) = R f ⊓ R g) :
    Chart R where
  zero := zero
  shifted := unit
  sup p q := by
    rcases half p q with e|e
    · exact e
    · symm
      apply eq_of_trace (sup_le (mono p (p.sup q) (fun _ => le_max_left ..))
        (mono q (p.sup q) (fun _ => le_max_right ..)))
      have m := (lin.sort p q).trans (tr_sort ..).symm
      rw [e] at m
      exact (add_left_cancel m).symm
  inf p q := by
    rcases half p q with e|e
    · apply eq_of_trace (le_inf (mono (p.inf q) p (fun _ => min_le_left ..))
        (mono (p.inf q) q (fun _ => min_le_right ..)))
      have m := (lin.sort p q).trans (tr_sort ..).symm
      rw [e] at m
      exact add_right_cancel m
    · exact e

end Chart

lemma hinge_compare (x y : P) (u v : Q)
    (e : ∀ c, tr (shift x c ⊔ y) - tr y = tr (shift u c ⊔ v) - tr v) :
    D (x ⊔ y) y = D (u ⊔ v) v := by
  let f c := D (shift x c ⊔ y) y - D (shift u c ⊔ v) v
  have k (s t : ℝ) : f t - f s = 0 := by
    refine quadratic_zero (fun a b => f b - f a) (by intros; ring) (C := 2) (fun a b => ?_) s t
    have A := D_taylor (shift x a) y (b-a)
    have B := D_taylor (shift u a) v (b-a)
    rw [e] at A
    rw [shift_add,add_sub_cancel] at A B
    rcases abs_le.mp A with ⟨A1,A2⟩
    rcases abs_le.mp B with ⟨B1,B2⟩
    unfold f
    exact abs_le.mpr ⟨by linear_combination A1+B2, by linear_combination A2+B1⟩
  have z : f 0 = 0 := by
    have t := (Plane.tail_limit x y).sub (Plane.tail_limit u v)
    rw [sub_self] at t
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n : ℕ => (sub_eq_zero.mp (k 0 (-n))).symm) t
  simpa [f,sub_eq_zero] using z

/-- Two realizations of the same chart. -/
structure Twin (R : Label → P) (S : Label → Q) : Prop where
  left : Chart R
  right : Chart S
  mass {f} : PL f → tr (R f) = tr (S f)

variable {R : Label → P} {S : Label → Q} {f g : Label}

lemma Twin.iso (h : Twin R S) (p : PL f) (q : PL g) :
    D (R f) (R g) = D (S f) (S g) := by
  have k {f g} (a : PL f) (b : PL g) :
      D (R f ⊔ R g) (R g) = D (S f ⊔ S g) (S g) := by
    refine hinge_compare _ _ _ _ (fun c => ?_)
    rw [← h.left.shifted a, ← h.right.shifted a,
      ← h.left.sup (a.add (PL.const _)) b, ← h.right.sup (a.add (PL.const _)) b,
      h.mass ((a.add (PL.const _)).sup b),h.mass b]
  rw [← D_top (R f), ← D_top (S f), k p q,
    D_sym (R f), sup_comm (R f), k q p, sup_comm (S g), D_sym _ (S f)]

def aim (R : Label → P) (v : Phase) : P := R (fun z => v.1*z.1 + v.2*z.2)

lemma Chart.aim_zero (h : Chart R) : aim R 0 = 0 := by simp [aim,h.zero]

lemma Chart.unique {S : Label → P} (h : Chart R) (k : Chart S) (e : ∀ v, aim R v = aim S v)
    (p : PL f) : R f = S f := by
  induction p with
  | aff a b c =>
    rw [h.shifted (PL.dir ..),k.shifted (PL.dir ..)]
    exact congrArg (shift · c) (e (a,b))
  | sup p q i j => rw [h.sup p q,k.sup p q,i,j]
  | inf p q i j => rw [h.inf p q,k.inf p q,i,j]

@[simp] lemma Plane.aim_eq (A : Plane P) (v : Phase) : aim A.render v = A.base v :=
  A.render_dir ..

lemma Chart.render (h : Chart R) {A : Plane P} (e : ∀ v, aim R v = A.base v) (p : PL f) :
    R f = A.render f :=
  h.unique A.chart (fun v => by rw [e,A.aim_eq]) p

variable {A : Plane Q}

def Twin.plane (h : Twin R A.render) : Plane P where
  base := aim R
  flat := by
    have d (x y : Phase) : D (aim R x) (aim R y) = D (A.base x) (A.base y) := by
      rw [← A.aim_eq,← A.aim_eq]
      exact h.iso (PL.dir ..) (PL.dir ..)
    refine ⟨⟨h.left.aim_zero,fun x y c => by rw [d,d,A.flat.move]⟩,?_⟩
    intro x t
    rw [← h.left.aim_zero,d,d,A.flat.base,A.flat.speed]

lemma Twin.render (h : Twin R A.render) (p : PL f) : h.plane.render f = R f :=
  (h.left.render (fun _ => rfl) p).symm

lemma Chart.same (h : Chart R) {S : Label → P}
    (mono : ∀ {f g}, PL f → PL g → f ≤ g → S f ≤ S g)
    (m : ∀ {f}, PL f → tr (S f) = tr (R f))
    (e : ∀ a b c, S (fun z => a*z.1+b*z.2+c) = R (fun z => a*z.1+b*z.2+c))
    (p : PL f) : S f = R f := by
  induction p with
  | aff a b c => exact e a b c
  | sup p q i j =>
    symm
    refine eq_of_trace ?_ (m (p.sup q)).symm
    rw [h.sup p q, ← i, ← j]
    exact sup_le (mono p (p.sup q) (fun _ => le_max_left ..))
      (mono q (p.sup q) (fun _ => le_max_right ..))
  | inf p q i j =>
    refine eq_of_trace ?_ (m (p.inf q))
    rw [h.inf p q, ← i, ← j]
    exact le_inf (mono (p.inf q) p (fun _ => min_le_left ..))
      (mono (p.inf q) q (fun _ => min_le_right ..))

end OAI.NumberTheory.RankCircuits.Velo
