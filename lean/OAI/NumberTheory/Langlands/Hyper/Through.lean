module

public import OAI.NumberTheory.Langlands.Hyper.Coh
public import OAI.NumberTheory.Langlands.Hyper.Grade.Assemble
public import OAI.NumberTheory.Langlands.Hyper.HyperSplit

/-!
# Isomorphisms in a range
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k]

namespace Grade
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Graded, and isomorphism through `n`. -/
structure Through (g : Grade k V) (h : Grade k W) (n : ℤ) (f : V →ₗ[k] W) : Prop where
  degree : g.Degree h 0 f
  mono {i x} : i ≤ n → g.Homog i x → f x = 0 → x = 0
  epi {i y} : i ≤ n → h.Homog i y → ∃ x, g.Homog i x ∧ f x = y

namespace Through
variable {g : Grade k V} {h : Grade k W} {n : ℤ} {f : V →ₗ[k] W}
  (t : g.Through h n f)
include t

lemma inj {i x y} (hi : i ≤ n) (hx : g.Homog i x) (hy : g.Homog i y)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp (t.mono hi ((g.piece i).sub_mem hx hy) (by rw [map_sub, e, sub_self]))

def equiv {i} (hi : i ≤ n) : g.piece i ≃ₗ[k] h.piece i :=
  LinearEquiv.ofBijective (f.restrict fun _ => t.degree.pres)
    ⟨fun x y e => Subtype.ext (t.inj hi x.prop y.prop (congrArg Subtype.val e)),
      fun y => by
        obtain ⟨x,hx,e⟩ := t.epi hi y.prop
        exact ⟨⟨x,hx⟩, Subtype.ext e⟩⟩

variable [CharZero k]

def back : W →ₗ[k] V :=
  h.assemble fun i => if hi : i ≤ n then
    (g.piece i).subtype.comp (t.equiv hi).symm.toLinearMap else 0

lemma back_left {i x} (hi : i ≤ n) (hx : g.Homog i x) : t.back (f x) = x := by
  rw [back, (t.degree.pres hx).assemble, dite_eq_left hi]
  exact congrArg Subtype.val ((t.equiv hi).symm_apply_apply ⟨x,hx⟩)

lemma back_right {i y} (hi : i ≤ n) (hy : h.Homog i y) : f (t.back y) = y := by
  obtain ⟨x,hx,rfl⟩ := t.epi hi hy
  rw [t.back_left hi hx]

lemma back_zero {i y} (hi : ¬ i ≤ n) (hy : h.Homog i y) : t.back y = 0 := by
  rw [back, hy.assemble, dite_eq_right hi]
  rfl

lemma back_pres {i y} (hy : h.Homog i y) : g.Homog i (t.back y) := by
  by_cases hi : i ≤ n
  · obtain ⟨x,hx,rfl⟩ := t.epi hi hy
    rw [t.back_left hi hx]; exact hx
  · rw [t.back_zero hi hy]
    exact Weight.zero

lemma back_degree : h.Degree g 0 t.back :=
  degree_of_homog fun _ _ hx => by rw [add_zero]; exact t.back_pres hx

end Through
end Grade

variable [CharZero k]
  {A B D : Type*} [Ring A] [Ring B] [Ring D] [Algebra k A] [Algebra k B] [Algebra k D]
  {a : Signed k A} {b : Signed k B} {d : Signed k D}

/-- If g kills all higher degrees, it factors through f. -/
lemma Grade.Through.factor (hb : b.From 0) (f : a.Hom b) {n : ℤ}
    (t : a.Through b.toGrade n f.toLinearMap)
    (g : a.Hom d) (hg : ∀ i x, a.Homog i x → n < i → g x = 0) :
    ∃ h : b.Hom d, ∀ x, h (f x) = g x := by
  let h := g.toLinearMap.comp t.back
  have fac x : h (f x) = g x := by
    induction x using a.induction with
    | homog i x hx =>
      change g (t.back (f.toLinearMap x)) = _
      by_cases hi : i ≤ n
      · rw [t.back_left hi hx]
      · rw [t.back_zero hi (t.degree.pres hx), map_zero, hg i x hx (lt_of_not_ge hi)]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  have kill i x (hx : b.Homog i x) (hi : ¬ i ≤ n) : h x = 0 := by
    change g (t.back x) = _
    rw [t.back_zero hi hx, map_zero]
  have one : h 1 = 1 := by rw [← map_one f, fac, map_one]
  have mul (x y) : h (x*y) = h x * h y := by
    induction x using b.induction with
    | add _ _ hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
    | homog i x hx =>
      induction y using b.induction with
      | add _ _ hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
      | homog j y hy =>
        by_cases hi0 : i < 0
        · rw [hb hi0 hx, zero_mul, map_zero, zero_mul]
        by_cases hj0 : j < 0
        · rw [hb hj0 hy, mul_zero, map_zero, mul_zero]
        by_cases hi : i ≤ n
        · by_cases hj : j ≤ n
          · obtain ⟨x',_,rfl⟩ := t.epi hi hx
            obtain ⟨y',_,rfl⟩ := t.epi hj hy
            change h (f x' * f y') = h (f x') * h (f y')
            rw [← map_mul, fac, fac, fac, map_mul]
          · rw [kill _ _ (b.homog_mul hx hy) (by omega), kill _ _ hy hj, mul_zero]
        · rw [kill _ _ (b.homog_mul hx hy) (by omega), kill _ _ hx hi, zero_mul]
  exact ⟨{ toAlgHom := AlgHom.ofLinearMap h one mul
           degree := g.degree.comp t.back_degree }, fac⟩

/-- Compatibility conditions for truncating the algebra at its internal grading. -/
structure High (a : Signed k A) (g : Grade k A) : Prop where
  nonneg : g.From 0
  spin (t) : g.Degree g 0 (a.scale t)
  prod {i j x y} : g.Homog i x → g.Homog j y → g.Homog (i+j) (x*y)

namespace High
variable {g : Grade k A} (hg : High a g) (n : ℤ)
include hg

lemma cut_mul (x y) :
    g.cutoff n (x*y) = g.cutoff n (g.cutoff n x * g.cutoff n y) := by
  induction x using g.induction with
  | add _ _ hx hy => simp only [add_mul, map_add]; rw [hx, hy]
  | homog i x hx =>
    induction y using g.induction with
    | add _ _ hx hy => simp only [mul_add, map_add]; rw [hx, hy]
    | homog j y hy =>
      by_cases hi : i < 0
      · rw [hg.nonneg hi hx]; simp
      by_cases hj : j < 0
      · rw [hg.nonneg hj hy]; simp
      rw [hx.cutoff_eq, hy.cutoff_eq]
      split_ifs
      · rfl
      · rw [mul_zero, map_zero, (hg.prod hx hy).cutoff_eq, ite_eq_right (by omega)]
      all_goals rw [zero_mul, map_zero, (hg.prod hx hy).cutoff_eq, ite_eq_right (by omega)]

def ideal : Ideal A where
  carrier := {x | g.cutoff n x = 0}
  zero_mem' := map_zero _
  add_mem' := by rintro x y hx hy; exact (map_add _ _ _).trans ((congrArg₂ _ hx hy).trans (add_zero _))
  smul_mem' := by
    intro x y hy
    change g.cutoff n y = 0 at hy
    change g.cutoff n (x*y) = 0
    rw [hg.cut_mul, hy, mul_zero, map_zero]

instance : (hg.ideal n).IsTwoSided where
  mul_mem_of_left := by
    intro x y hx
    change g.cutoff n x = 0 at hx
    change g.cutoff n (x*y) = 0
    rw [hg.cut_mul, hx, zero_mul, map_zero]

lemma stable (t) : ∀ x ∈ hg.ideal n, a.scale t x ∈ hg.ideal n := by
  intro x hx
  change g.cutoff n x = 0 at hx
  change g.cutoff n (a.scale t x) = 0
  rw [(hg.spin t).cutoff _ n (add_zero n), hx, map_zero]

abbrev target := a.quotient _ (hg.stable n)

abbrev q : a.Hom (hg.target n) := a.mkQ _ _

lemma zero_iff (x) : hg.q n x = 0 ↔ g.cutoff n x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma kill {i x} (hx : g.Homog i x) (hi : n < i) : hg.q n x = 0 := by
  rw [hg.zero_iff, hx.cutoff_eq, ite_eq_right (not_le.mpr hi)]

lemma inj {i x} (hx : g.Homog i x) (hi : i ≤ n) : hg.q n x = 0 ↔ x = 0 := by
  rw [hg.zero_iff, hx.cutoff_eq, ite_eq_left hi]

end High
end OAI.NumberTheory.Langlands.Hyper
